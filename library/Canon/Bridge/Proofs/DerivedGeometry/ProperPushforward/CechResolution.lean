import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SystemHomology
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.UpperBound
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Resolving a sheaf in the heart by sheaves pushed forward from the opens

A sheaf with homology only in degree zero at the charts in finitely many affine opens maps to the
sum of the pushforwards of its restrictions with cone of the same kind, and for that sum the
augmented complex at the initial point of an open of the target is exact and the pushforward has
homology only in degree zero.

## Main results

* `DerivedGeometry.Prestack.exists_cechResolution`: the triangle.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace CategoryTheory.Functor

variable {C C' : Type*} [Category* C] [Category* C'] [HasShift C ℤ] [HasShift C' ℤ]
  [HasZeroObject C] [HasZeroObject C'] [Preadditive C] [Preadditive C']
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C' n).Additive] [Pretriangulated C] [Pretriangulated C']
  (L : C ⥤ C') [L.CommShift ℤ] [L.IsTriangulated]

/-- A triangulated functor that turns the composite of the first map of a triangle with some map
into an isomorphism makes the end a retract of the middle. -/
theorem nonempty_retract_of_isIso_map_comp {A B B' D : C} {f : A ⟶ B} {g : B ⟶ D}
    {h : D ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (p : B ⟶ B')
    (hiso : IsIso (L.map (f ≫ p))) : Nonempty (Retract (L.obj D) (L.obj B)) := by
  rw [L.map_comp] at hiso
  have : Mono (L.map f) := mono_of_mono _ (L.map p)
  have hT' := L.map_distinguished _ hT
  have hz := Triangle.mor₃_eq_zero_of_mono₁ _ hT' this
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₃ _ hT' (𝟙 (L.obj D))
    ((congrArg (𝟙 (L.obj D) ≫ ·) hz).trans comp_zero)
  exact ⟨⟨r, L.map g, hr.symm⟩⟩

end CategoryTheory.Functor

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {κ : Type}
  (P : κ → Set (X.points _⦋0⦌))

/-- Sheaves with homology only in degree zero at the charts in the members of a family. -/
def heartOn : ObjectProperty (hoFunctor.obj (QCoh X : SSet.{u + 1})) := fun M =>
  ∀ i, ∀ c : AffineChart X, c.1.1.1 ∈ P i → ∀ n : ℤ, n ≠ 0 →
    Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, M)).module

variable {P}

/-- A retract on an open keeps vanishing of homology at the points of the open. -/
theorem subsingleton_sheafHomologyIn_of_retract_pullback {Q : Set (X.points _⦋0⦌)}
    {hQ : ∀ a b, Edge a b → a ∈ Q → b ∈ Q} {B C : hoFunctor.obj (QCoh X : SSet.{u + 1})}
    (e : Retract ((hoFunctor.map (underlyingPullback (subprestackMap X hQ))).toFunctor.obj C)
      ((hoFunctor.map (underlyingPullback (subprestackMap X hQ))).toFunctor.obj B))
    {v : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hv : v.1.1 ∈ Q) (n : ℤ)
    (hB : Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk v, B)).module) :
    Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk v, C)).module := by
  obtain ⟨x, hx⟩ := exists_point_pullback (hP := hQ) n hv
  refine (congrArg (fun o : RingModule k => Subsingleton o.module) (hx C)).mpr ?_
  exact subsingleton_sheafHomologyIn_of_retract x n e
    ((congrArg (fun o : RingModule k => Subsingleton o.module) (hx B)).mp hB)

variable {f : X ⟶ Y}
  (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i))
  {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
  (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⊣ G)

include hP in
/-- **The augmented complex of a sheaf pushed forward from a member is exact.** -/
theorem isAugmentedExact_openPushforward [LinearOrder κ] [Fintype κ]
    (hX : HasAffineDiagonal X.proj) (hY : HasAffineDiagonal Y.proj) (D : CoverPoints f P)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R) (i : κ)
    {Gj : ((SSet.truncation 2).obj
        (QCoh (subprestack X (D.mem_of_edge i)) : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory}
    (adjj : mapHomotopyCategory ((SSet.truncation 2).map
      (underlyingPullback (subprestackMap X (D.mem_of_edge i)))) ⊣ Gj) [Gj.Full] [Gj.Faithful]
    (M : ((SSet.truncation 2).obj
      (QCoh (subprestack X (D.mem_of_edge i)) : SSet.{u + 1})).HomotopyCategory) :
    FinsetComplex.IsAugmentedExact ((D.system G adj.counit hR).obj (Gj.obj M)) := by
  have hT := isEquivalence_toAnimated k
  refine D.isAugmentedExact_system G adj.counit hR _ i ?_ fun s => ?_
  · exact bijective_counitHomologyIn_openPushforward hT (D.mem_of_edge i) (hP i).2 adjj hY f
      D.mem_target_of_edge (z := D.base) D.isInitial_base (S := coverSet f P D.target {i})
      (fun v => ⟨fun hv => ⟨hv.1 i (Finset.mem_singleton_self i), hv.2⟩,
        fun hv => ⟨fun l hl => Finset.mem_singleton.1 hl ▸ hv.1, hv.2⟩⟩)
      (d := D.point ⟨{i}, Finset.singleton_nonempty i⟩) (D.isInitial_point _) adj
      (D.structureArrow ⟨{i}, Finset.singleton_nonempty i⟩) 0 M
  · exact bijective_restriction_openPushforward hT (D.mem_of_edge i) (hP i).2 adjj hX
      (mem_coverSet_of_edge D.mem_of_edge D.mem_target_of_edge s.1) (D.isInitial_point s)
      (S := coverSet f P D.target (insert i s.1))
      (fun v => ⟨fun hv => ⟨hv.1 i (Finset.mem_insert_self i s.1),
          fun l hl => hv.1 l (Finset.mem_insert_of_mem hl), hv.2⟩,
        fun hv => ⟨fun l hl => (Finset.mem_insert.1 hl).elim (fun h => h ▸ hv.1) (hv.2.1 l),
          hv.2.2⟩⟩)
      (d := D.point ⟨insert i s.1, Finset.insert_nonempty i s.1⟩) (D.isInitial_point _) _ 0 M

variable [HasShift (hoFunctor.obj (QCoh X : SSet.{u + 1})) ℤ]
  [HasZeroObject (hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  [Preadditive (hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh X : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh X : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include φ hdist in
/-- In a triangle whose first map is split injective on an open the end is a retract of the middle
there. -/
theorem nonempty_retract_pullback {Q : Set (X.points _⦋0⦌)}
    {hQ : ∀ a b, Edge a b → a ∈ Q → b ∈ Q} {A B B' C : hoFunctor.obj (QCoh X : SSet.{u + 1})}
    {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _)
    (p : B ⟶ B')
    (hiso : IsIso ((hoFunctor.map (underlyingPullback (subprestackMap X hQ))).toFunctor.map
      (f ≫ p))) :
    Nonempty (Retract ((hoFunctor.map (underlyingPullback (subprestackMap X hQ))).toFunctor.obj C)
      ((hoFunctor.map (underlyingPullback (subprestackMap X hQ))).toFunctor.obj B)) := by
  have hSX := isStableCategory_qcoh X
  have hSU := isStableCategory_qcoh (subprestack X hQ)
  obtain ⟨_, _, _, _, _, φU, _, hdistU⟩ := exists_isTriangulated_hoFunctor _ hSU
  have := hSX.quasicategory
  have := hSU.quasicategory
  let j := subprestackMap X hQ
  obtain ⟨_, hLt⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh X : SSet.{u + 1})) (D := (QCoh (subprestack X hQ) : SSet.{u + 1}))
    (F := underlyingPullback j) (preservesSmallColimits_underlyingPullback_field j)
    hSU.exists_zero φ φU hSX.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh X) fun _ => inferInstance) hdist hdistU
  exact Functor.nonempty_retract_of_isIso_map_comp
    (hoFunctor.map (underlyingPullback j)).toFunctor hT p hiso

variable [HasShift (hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (φ' : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  (hdist' : ∀ T : Triangle (hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ' T)

include φ hdist φ' hdist' hP in
/-- **The resolution.** -/
theorem exists_cechResolution [LinearOrder κ] [Fintype κ] (hX : HasAffineDiagonal X.proj)
    (hY : HasAffineDiagonal Y.proj) (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)}
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q) (hD : D.target = {v | v.1.1 ∈ Q})
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)
    [(D.systemHo G adj.counit hR).Additive]
    {H : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    [H.Additive] (e : H ≅ G)
    {F : hoFunctor.obj (QCoh X : SSet.{u + 1})} (hF : heartOn P F) :
    ∃ (L C : hoFunctor.obj (QCoh X : SSet.{u + 1})) (η : F ⟶ L) (g : L ⟶ C)
      (δ : C ⟶ F⟦(1 : ℤ)⟧), Triangle.mk η g δ ∈ distTriang _ ∧ heartOn P L ∧ heartOn P C ∧
        FinsetComplex.IsAugmentedExact ((D.systemHo G adj.counit hR).obj L) ∧
        ∀ n : ℤ, n ≠ 0 → Subsingleton ((sheafHomologyIn n Y).obj
          (HomotopyCategory.mk D.base.1, G.obj L)).module := by
  classical
  have hT := isEquivalence_toAnimated k
  obtain ⟨T, hDR, hDP, z, hz, d, hd⟩ := D
  obtain rfl : T = {v | v.1.1 ∈ Q} := hD
  let D : CoverPoints f P := ⟨_, hDR, hDP, z, hz, d, hd⟩
  choose Gj adjj hfull hfaith using fun i => exists_openPushforward hT hX (hDP i) (hP i).2
  let B : κ → hoFunctor.obj (QCoh X : SSet.{u + 1}) := fun i => (Gj i).obj
    ((mapHomotopyCategory ((SSet.truncation 2).map
      (underlyingPullback (subprestackMap X (hDP i))))).obj F)
  have : HasFiniteBiproducts (hoFunctor.obj (QCoh X : SSet.{u + 1})) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let η : F ⟶ ⨁ B := biproduct.lift fun i => (adjj i).unit.app F
  obtain ⟨C, g, δ, hT'⟩ := Pretriangulated.distinguished_cocone_triangle η
  have hsum : ∑ i, biproduct.π B i ≫ biproduct.ι B i = 𝟙 (⨁ B) := by
    simp
  have hB : ∀ (c : AffineChart X) (l : κ), c.1.1.1 ∈ P l → ∀ i (n : ℤ), n ≠ 0 →
      Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, B i)).module := by
    intro c l hc i n hn
    have := hfull i
    have := hfaith i
    obtain ⟨e, heP, -, he⟩ :=
      exists_chart_openPushforward hT (adjj i) hX (hP i).1 (hP i).2 c
    exact he n _ (subsingleton_sheafHomologyIn_openPushforward (adjj i) n heP F
      (hF i e heP n hn))
  have hL : heartOn P (⨁ B) := fun l c hc n hn =>
    subsingleton_sheafHomologyIn_of_sum φ (isStableCategory_qcoh X) hdist _ _ hsum
      fun i => hB c l hc i n hn
  refine ⟨⨁ B, C, η, g, δ, hT', hL, fun l c hc n hn => ?_, ?_, fun n hn => ?_⟩
  · have := hfull l
    have := hfaith l
    obtain ⟨e⟩ := nonempty_retract_pullback φ hdist (hQ := hDP l) hT' (biproduct.π B l) (by
      rw [show η ≫ biproduct.π B l = (adjj l).unit.app F from biproduct.lift_π _ _]
      have hc₂ : IsIso ((mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback
          (subprestackMap X (hDP l))))).map ((adjj l).unit.app F) ≫ (adjj l).counit.app _) :=
        ((adjj l).left_triangle_components F).symm ▸ IsIso.id _
      have hc₁ : IsIso ((adjj l).counit.app ((mapHomotopyCategory ((SSet.truncation 2).map
          (underlyingPullback (subprestackMap X (hDP l))))).obj F)) :=
        ((asIso (adjj l).counit).app _).isIso_hom
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hc₁ hc₂)
    exact subsingleton_sheafHomologyIn_of_retract_pullback e hc n (hL l c hc n hn)
  · refine FinsetComplex.IsAugmentedExact.obj_of_sum_eq_id (D.systemHo G adj.counit hR) _ _ hsum
      fun i => ?_
    have := hfull i
    have := hfaith i
    exact isAugmentedExact_openPushforward hP adj hX hY D hR i (adjj i) _
  · refine subsingleton_sheafHomologyIn_of_iso _ n (e.app _)
      (subsingleton_sheafHomologyIn_of_sum φ' (isStableCategory_qcoh Y) hdist'
        (A := fun i => H.obj (B i)) (fun i => H.map (biproduct.π B i))
        (fun i => H.map (biproduct.ι B i))
        (by simp only [← H.map_comp, ← H.map_sum, hsum, H.map_id]) fun i =>
          subsingleton_sheafHomologyIn_of_iso _ n (e.app _).symm ?_)
    have := hfull i
    have := hfaith i
    exact subsingleton_pushforward_openPushforward hP hY adj D hQ rfl i (adjj i) F n
      fun c hc => hF i c hc n hn

end DerivedGeometry.Prestack

end
