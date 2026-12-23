import Canon.InfinityCat.InducedModuleMap
import Canon.InfinityCat.ExteriorProduct.Sanity
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Tests of induced maps of tensored infinity-categories

A monoidal functor under `A` induces exactly one map, which is linear and sends a marked object
to its image; identities and composites are induced.  For a nontrivial monoid the identity is
not induced by the trivial endomorphism.  Of the two constants in a discrete category with two
objects, the swap carries one to the other and the identity does not.

In the interval a natural transformation with one invertible component makes no square commute;
in the groupoid with two isomorphic objects a square commutes that does not commute on the nose.
With values in the subcategory with the two objects and only identities it does not commute.
Squares paste, and commuting survives replacing either family or the map of parameters by a
naturally equivalent one.
-/

namespace InfinityCat.InducedModuleMapSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open MonoidNerve

variable {A B B' B'' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
  {q' : B' ⟶ NDelta.{u} 1} {q'' : B'' ⟶ NDelta.{u} 1} {g : A ⟶ B} {g' : A ⟶ B'}
  {g'' : A ⟶ B''} {w : B ⟶ B'} {S : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q' g'}

/-- The identity is induced by the identity. -/
theorem isInducedModuleMap_id (q : B ⟶ NDelta.{u} 1) (g : A ⟶ B) :
    IsInducedModuleMap q q g g (𝟙 B) (𝟙 _) :=
  ⟨Category.id_comp _, by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩

/-- A composite of induced maps is induced by the composite. -/
theorem isInducedModuleMap_comp (hS : IsInducedModuleMap q q' g g' w S) {w' : B' ⟶ B''}
    {S' : leftModuleOfFunctor q' g' ⟶ leftModuleOfFunctor q'' g''}
    (hS' : IsInducedModuleMap q' q'' g' g'' w' S') :
    IsInducedModuleMap q q'' g g'' (w ≫ w') (S ≫ S') :=
  ⟨by rw [Category.assoc, hS'.1, hS.1],
    by rw [Category.assoc, hS'.2, reassoc_of% hS.2, CategoryTheory.Functor.map_comp]⟩

/-- There is at most one induced map. -/
theorem eq_of_isInducedModuleMap (hS : IsInducedModuleMap q q' g g' w S)
    {S' : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q' g'}
    (hS' : IsInducedModuleMap q q' g g' w S') : S = S' := by
  refine pullback.hom_ext (hS.1.trans hS'.1.symm) ?_
  rw [← cancel_mono (selfTensored q').ι, Category.assoc, Category.assoc]
  exact hS.2.trans hS'.2.symm

/-- The marked source goes to its image. -/
theorem source_of_isInducedModuleMap (hS : IsInducedModuleMap q q' g g' w S) :
    S ≫ leftModuleOfFunctor.source q' g' = leftModuleOfFunctor.source q g ≫ w := by
  have h := hS.2 =≫ arrowEnd B' 0
  rw [Category.assoc, Category.assoc, map_arrowEnd, ← Category.assoc] at h
  simp only [leftModuleOfFunctor.arrow, Category.assoc] at h
  simpa only [leftModuleOfFunctor.source, selfTensored.source, Category.assoc] using h

/-- A monoidal functor under `A` induces a map. -/
theorem exists_isInducedModuleMap (hw : IsMonoidalFunctor q q' w) (hgw : g ≫ w = g') :
    ∃ S, IsInducedModuleMap q q' g g' w S := by
  let k : leftModuleOfFunctor q g ⟶ (ihom (Δ[1] : SSet.{u})).obj B' :=
    leftModuleOfFunctor.arrow q g ≫ (ihom (Δ[1] : SSet.{u})).map w
  have h₁ : k ≫ (ihom (Δ[1] : SSet.{u})).map q' =
      (k ≫ arrowEnd B' 1 ≫ q') ≫ NDelta.markedArrow := by
    simp only [k, leftModuleOfFunctor.arrow, Category.assoc]
    rw [← Functor.map_comp, hw.1, selfTensored.ι_map, reassoc_of% map_arrowEnd w 1,
      reassoc_of% hw.1, selfTensored.toBase]
    rfl
  have h₂ : ∀ y, IsCoCartesianEdge q' (ihomEdge (k.app _ y)) := fun y => by
    change IsCoCartesianEdge q' (ihomEdge
      (((ihom (Δ[1] : SSet.{u})).map w).app _ ((leftModuleOfFunctor.arrow q g).app _ y)))
    rw [ihomEdge_map_app]
    exact hw.2 _ (selfTensored.isCoCartesianEdge_vertex
      ((pullback.snd g (selfTensored.toOperad q)).app _ y))
  refine ⟨pullback.lift (pullback.fst _ _) (Subcomplex.lift k (selfTensored.range_le k h₁ h₂)) ?_,
    pullback.lift_fst _ _ _, ?_⟩
  · change _ = Subcomplex.lift k _ ≫ (selfTensored q').ι ≫ arrowEnd B' 1
    rw [Subcomplex.lift_ι_assoc]
    simp only [k, leftModuleOfFunctor.arrow, Category.assoc]
    rw [map_arrowEnd, ← hgw, pullback.condition_assoc]
    rfl
  · rw [leftModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]

/-- Between monoidal infinity-categories the induced map is linear. -/
theorem isLinearFunctor_of_isInducedModuleMap (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q')
    (hg : IsMonoidalFunctor p q g) (hg' : IsMonoidalFunctor p q' g')
    (hw : IsMonoidalFunctor q q' w) (hS : IsInducedModuleMap q q' g g' w S) :
    IsLinearFunctor p (leftModuleOfFunctor.toAlgebra q g)
      (leftModuleOfFunctor.toAlgebra q' g') S := by
  refine ⟨hS.1, fun e he => ?_⟩
  obtain ⟨h₁, h₂⟩ := (hg.isCoCartesianEdge_module_iff hp hq e).1 he
  refine (hg'.isCoCartesianEdge_module_iff hp hq' _).2 ⟨?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, hS.1]
    exact h₁
  · rw [← NatTrans.comp_app_apply, source_of_isInducedModuleMap hS, NatTrans.comp_app_apply]
    exact hw.2 _ h₂

variable (M : Type u) [Monoid M]

/-- The trivial endomorphism of a nontrivial monoid is a monoidal functor under the point, and
does not induce the identity. -/
theorem not_isInducedModuleMap_trivial [Nontrivial M] :
    IsMonoidalFunctor (proj M) (proj M) (proj M ≫ unitMap M) ∧
      unitMap M ≫ proj M ≫ unitMap M = unitMap M ∧
      ¬ IsInducedModuleMap (proj M) (proj M) (unitMap M) (unitMap M) (proj M ≫ unitMap M)
        (𝟙 (leftModuleOfFunctor (proj M) (unitMap M))) := by
  have hu := ExteriorProductSanity.isMonoidalFunctor_unitMap M
  refine ⟨⟨by rw [Category.assoc, hu.1, Category.comp_id], fun _ _ =>
    isCoCartesianEdge_nerveMap_π _ _⟩, by rw [reassoc_of% hu.1], fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  obtain ⟨b, -, hb⟩ := ExteriorProductSanity.exists_bar_object M 1 x
  have e := congrArg (fun φ => φ.app (op ⦋0⦌)
    ((pullback.snd _ _ : functorBar (proj M) (proj M) (unitMap M) (unitMap M) ⟶ _).app _ b))
    (source_of_isInducedModuleMap h)
  rw [Category.id_comp, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hb] at e
  have hone : (unitMap M).app (op ⦋0⦌) (NDelta.pt fun _ => ⦋1⦌) = (object M (1 : M)).1 :=
    (nerveMap_app_mk₀ _ _).trans (MonoidNerve.vertex_one M fun _ => 1)
  rw [← MonoidNerve.vertex_one M fun _ => x, proj_vertex, hone,
    MonoidNerve.vertex_one M fun _ => x] at e
  exact hx ((element_object M _).symm.trans
    ((congrArg (element M) (Subtype.ext e)).trans (element_object M _)))

/-! ### Families of functors -/

variable {K N N' N'' T T' T'' : SSet.{u}}

/-- A square that commutes on the nose commutes with postcomposition. -/
theorem commutesWithPostcomposition_of_eq {L : ((ihom K).obj N).Subcomplex}
    {L' : ((ihom K).obj N').Subcomplex} (S : N ⟶ N') (κ : T ⟶ T') (Φ : T ⟶ (L : SSet.{u}))
    (Φ' : T' ⟶ (L' : SSet.{u})) (h : κ ≫ Φ' ≫ L'.ι = Φ ≫ L.ι ≫ (ihom K).map S) :
    CommutesWithPostcomposition S κ Φ Φ' :=
  ⟨κ ≫ Φ', (Category.assoc _ _ _).trans h, areNaturallyEquivalent_refl _⟩

/-- Along identities the notion is natural equivalence. -/
theorem commutesWithPostcomposition_id_iff {L : ((ihom K).obj N).Subcomplex}
    (Φ Φ' : T ⟶ (L : SSet.{u})) :
    CommutesWithPostcomposition (𝟙 N) (𝟙 T) Φ Φ' ↔ AreNaturallyEquivalent Φ Φ' := by
  refine ⟨fun ⟨Ψ, h, hΨ⟩ => ?_, fun h => ⟨Φ, by simp, by rwa [Category.id_comp]⟩⟩
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  rwa [(cancel_mono L.ι).1 h, Category.id_comp] at hΨ

/-- The constants at the two objects of the discrete category on two objects form families over
the point. -/
theorem exists_constantFunctor (b : Bool) :
    ∃ Φ : Δ[0] ⟶ ((⊤ : ((ihom (Δ[0] : SSet.{u})).obj
        (nerve (Discrete (ULift.{u} Bool)))).Subcomplex) : SSet.{u}),
      Φ ≫ Subcomplex.ι _ = SSet.const (homVertexEquiv _ _
        (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b))))) :=
  ⟨Subcomplex.lift _ le_top, Subcomplex.lift_ι _ _⟩

/-- **Postcomposition matters.**  The swap of the two objects carries the constant at one to the
constant at the other; the identity does not. -/
theorem commutesWithPostcomposition_swap
    (Φ : Bool → (Δ[0] ⟶ ((⊤ : ((ihom (Δ[0] : SSet.{u})).obj
      (nerve (Discrete (ULift.{u} Bool)))).Subcomplex) : SSet.{u})))
    (hΦ : ∀ b, Φ b ≫ Subcomplex.ι _ = SSet.const (homVertexEquiv _ _
      (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b)))))) :
    CommutesWithPostcomposition (nerveMap (Discrete.functor fun b : ULift.{u} Bool =>
        Discrete.mk (ULift.up (!b.down)))) (𝟙 _) (Φ false) (Φ true) ∧
      ¬ CommutesWithPostcomposition (𝟙 _) (𝟙 _) (Φ false) (Φ true) := by
  refine ⟨commutesWithPostcomposition_of_eq _ _ _ _ ?_, fun h => ?_⟩
  · rw [Category.id_comp, hΦ, reassoc_of% hΦ, const_comp]
    refine congrArg SSet.const ((homVertexEquiv _ _).symm.injective ?_)
    rfl
  let e : (ihom (Δ[0] : SSet.{u})).obj (nerve (Discrete (ULift.{u} Bool))) ⟶ nerve _ :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev _).app _
  obtain ⟨H, h₀, h₁, -⟩ := (commutesWithPostcomposition_id_iff _ _).1 h
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let E := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H ≫ Subcomplex.ι _ ≫ e)
  have hE : ∀ (i : Fin 2) (b : Bool),
      (nerve _).δ i E = e.app _ (homVertexEquiv _ _
        (SSet.const (X := Δ[0]) (nerveEquiv.symm (Discrete.mk (ULift.up.{u} b))))) →
      ((nerve (Discrete (ULift.{u} Bool))).δ i E).obj 0 = Discrete.mk (ULift.up b) :=
    fun i b he => by rw [he]; rfl
  have f := hE 1 false ((δ_one_component _ k).trans (by rw [reassoc_of% h₀, reassoc_of% hΦ]; rfl))
  have t := hE 0 true ((δ_zero_component _ k).trans (by rw [reassoc_of% h₁, reassoc_of% hΦ]; rfl))
  have hom : E.obj 0 = E.obj 1 := Discrete.ext (Discrete.eq_of_hom (E.map' 0 1))
  exact absurd (congrArg (fun d => d.as.down) (f.symm.trans (hom.trans t))) (by decide)

/-- The functor out of the point with a given value, as an object of all functors out of the
point. -/
noncomputable def pointFunctors (N : SSet.{u}) :
    N ⟶ ((⊤ : ((ihom (Δ[0] : SSet.{u})).obj N).Subcomplex) : SSet.{u}) :=
  Subcomplex.lift (MonoidalClosed.curry (snd _ _)) le_top

/-- The value at the point of such a functor. -/
noncomputable def pointValue (N : SSet.{u}) :
    ((⊤ : ((ihom (Δ[0] : SSet.{u})).obj N).Subcomplex) : SSet.{u}) ⟶ N :=
  Subcomplex.ι _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev _).app _

/-- The value of the functor with a given value is that value. -/
theorem pointFunctors_value (N : SSet.{u}) : pointFunctors N ≫ pointValue N = 𝟙 N := by
  rw [pointFunctors, pointValue, Subcomplex.lift_ι_assoc]
  have h : MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) N) ≫
      lift (SSet.const (X := (ihom (Δ[0] : SSet.{u})).obj N) (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 N) ≫
        ((Δ[0] : SSet.{u}) ◁ MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) N)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [comp_lift, comp_const]
  rw [reassoc_of% h, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, lift_snd]

/-- For families of functors out of the point the notion along identities is natural equivalence
of the families of their values. -/
theorem commutesWithPostcomposition_point_iff (f g : T ⟶ N) :
    CommutesWithPostcomposition (𝟙 N) (𝟙 T) (f ≫ pointFunctors N) (g ≫ pointFunctors N) ↔
      AreNaturallyEquivalent f g := by
  rw [commutesWithPostcomposition_id_iff]
  exact ⟨fun h => by simpa [pointFunctors_value] using h.comp_right (pointValue N),
    fun h => h.comp_right _⟩

/-- **A natural transformation is not enough.**  On two points there is a natural transformation
between the families with values `0, 1` and `1, 1` in the interval, one of whose components is
invertible, and the square does not commute. -/
theorem not_commutesWithPostcomposition_of_transformation :
    ∃ (F G : Discrete (ULift.{u} Bool) ⥤ ULift.{u} (Fin 2)) (α : F ⟶ G),
      IsIso (α.app (Discrete.mk (ULift.up true))) ∧
        ι₀ ≫ nerveHomotopy α ≫ pointFunctors _ = nerveMap F ≫ pointFunctors _ ∧
        ι₁ ≫ nerveHomotopy α ≫ pointFunctors _ = nerveMap G ≫ pointFunctors _ ∧
        ¬ CommutesWithPostcomposition (𝟙 (nerve (ULift.{u} (Fin 2)))) (𝟙 _)
          (nerveMap F ≫ pointFunctors _) (nerveMap G ≫ pointFunctors _) := by
  let F : Discrete (ULift.{u} Bool) ⥤ ULift.{u} (Fin 2) :=
    Discrete.functor fun b => ⟨if b.down then 1 else 0⟩
  let G : Discrete (ULift.{u} Bool) ⥤ ULift.{u} (Fin 2) := Discrete.functor fun _ => ⟨1⟩
  let α : F ⟶ G := Discrete.natTrans fun b => homOfLE (show (F.obj b).down ≤ 1 from Fin.le_last _)
  refine ⟨F, G, α, ⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    by rw [← Category.assoc, ι₀_nerveHomotopy], by rw [← Category.assoc, ι₁_nerveHomotopy],
    fun h => ?_⟩
  have e := eq_of_areNaturallyEquivalent_nerve
    (fun x y i => le_antisymm (leOfHom i.hom) (leOfHom i.inv))
    ((commutesWithPostcomposition_point_iff _ _).1 h)
  have := congrArg (fun φ => ((φ.app (op ⦋0⦌)) (nerveEquiv.symm (Discrete.mk (ULift.up false))))) e
  exact absurd (congrArg (fun x => (x.obj 0).down) this) (by decide)

/-- The families of two naturally isomorphic functors make the square commute. -/
theorem commutesWithPostcomposition_of_iso {C : Type u} [Category.{0} C]
    {J : Type u} [Category.{0} J] {F G : J ⥤ C} (α : F ≅ G) :
    CommutesWithPostcomposition (𝟙 (nerve C)) (𝟙 _) (nerveMap F ≫ pointFunctors _)
      (nerveMap G ≫ pointFunctors _) :=
  (commutesWithPostcomposition_point_iff _ _).2 ⟨nerveHomotopy α.hom, ι₀_nerveHomotopy _,
    ι₁_nerveHomotopy _, (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance⟩

/-- **A natural equivalence is enough.**  In the groupoid with two isomorphic objects the square
commutes without commuting on the nose. -/
theorem commutesWithPostcomposition_codiscrete :
    ∃ F G : Codiscrete (ULift.{u} Bool) ⥤ Codiscrete (ULift.{u} Bool), nerveMap F ≠ nerveMap G ∧
      CommutesWithPostcomposition (𝟙 (nerve (Codiscrete (ULift.{u} Bool)))) (𝟙 _)
        (nerveMap F ≫ pointFunctors _) (nerveMap G ≫ pointFunctors _) := by
  let F := (Functor.const (Codiscrete (ULift.{u} Bool))).obj
    (⟨⟨false⟩⟩ : Codiscrete (ULift.{u} Bool))
  let G := (Functor.const (Codiscrete (ULift.{u} Bool))).obj
    (⟨⟨true⟩⟩ : Codiscrete (ULift.{u} Bool))
  refine ⟨F, G, fun h => ?_, commutesWithPostcomposition_of_iso
    (NatIso.ofComponents fun _ => ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)⟩
  have := congrArg (fun φ => ((φ.app (op ⦋0⦌)) (nerveEquiv.symm
    (⟨⟨false⟩⟩ : Codiscrete (ULift.{u} Bool))))) h
  exact absurd (congrArg (fun x => (x.obj 0).as.down) this) Bool.false_ne_true

/-- **The equivalence is taken in the subcategory.**  In the groupoid with two isomorphic objects
the constants at the objects are naturally equivalent, and the square they make does not commute
in the subcategory with these two objects and only their identities. -/
theorem not_commutesWithPostcomposition_ambient :
    ∃ (L' : ((ihom (Δ[0] : SSet.{u})).obj (nerve (AsSmall.{u} (Codiscrete Bool)))).Subcomplex)
      (Φ₁ Φ₂ : nerve (Discrete (ULift.{u} Unit)) ⟶ (L' : SSet.{u})),
      AreNaturallyEquivalent (Φ₁ ≫ L'.ι) (Φ₂ ≫ L'.ι) ∧
        ¬ CommutesWithPostcomposition (𝟙 _) (𝟙 _) Φ₁ Φ₂ := by
  let C := AsSmall.{u} (Codiscrete Bool)
  have hC (x y : C) : Subsingleton (x ⟶ y) := ⟨fun a b => ULift.ext a b rfl⟩
  let i : Discrete (ULift.{u} Bool) ⥤ C := Discrete.functor fun b => ⟨⟨b.down⟩⟩
  let j := nerveMap i ≫ pointFunctors (nerve C) ≫ Subcomplex.ι _
  let F : Bool → Discrete (ULift.{u} Unit) ⥤ Discrete (ULift.{u} Bool) := fun b =>
    Discrete.functor fun _ => Discrete.mk ⟨b⟩
  refine ⟨Subcomplex.range j, nerveMap (F false) ≫ Subcomplex.toRange j,
    nerveMap (F true) ≫ Subcomplex.toRange j, ?_, fun h => ?_⟩
  · let α : F false ⋙ i ≅ F true ⋙ i := NatIso.ofComponents (fun _ =>
      ⟨⟨PUnit.unit⟩, ⟨PUnit.unit⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
      fun _ => Subsingleton.elim _ _
    have := AreNaturallyEquivalent.comp_right
      (f := nerveMap (F false ⋙ i)) (g := nerveMap (F true ⋙ i))
      ⟨nerveHomotopy α.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
        (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance⟩
      (pointFunctors (nerve C) ≫ Subcomplex.ι _)
    exact this
  · have hi : Mono (nerveMap i) := by
      refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun x y e => ?_
      refine ComposableArrows.ext (fun m => ?_) fun m hm => Subsingleton.elim _ _
      exact Discrete.ext (congrArg (fun z => ULift.up.{u} (ULift.down (z.obj m)).as) e)
    have : SplitMono (pointFunctors (nerve C) ≫ Subcomplex.ι _) :=
      ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev _).app _,
        (Category.assoc _ _ _).trans (pointFunctors_value _)⟩
    have := this.mono
    have : Mono j := mono_comp _ _
    have e := ((commutesWithPostcomposition_id_iff _ _).1 h).comp_right (inv (Subcomplex.toRange j))
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at e
    have := congrArg
      (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk (ULift.up.{u} ()))))
      (eq_of_areNaturallyEquivalent_nerve
        (fun x y m => Discrete.ext (Discrete.eq_of_hom m.hom)) e)
    exact Bool.false_ne_true (congrArg (fun x => (x.obj 0).as.down) this)

variable {L : ((ihom K).obj N).Subcomplex} {L' : ((ihom K).obj N').Subcomplex}
  {L'' : ((ihom K).obj N'').Subcomplex} {S₀ : N ⟶ N'} {S₁ : N' ⟶ N''} {κ : T ⟶ T'}
  {κ' : T' ⟶ T''} {Φ : T ⟶ (L : SSet.{u})} {Φ' : T' ⟶ (L' : SSet.{u})}
  {Φ'' : T'' ⟶ (L'' : SSet.{u})}

/-- **Squares paste**, where the second map keeps the subcategories. -/
theorem commutesWithPostcomposition_comp [Quasicategory (L'' : SSet.{u})]
    (P : (L' : SSet.{u}) ⟶ (L'' : SSet.{u})) (hP : P ≫ L''.ι = L'.ι ≫ (ihom K).map S₁)
    (h : CommutesWithPostcomposition S₀ κ Φ Φ')
    (h' : CommutesWithPostcomposition S₁ κ' Φ' Φ'') :
    CommutesWithPostcomposition (S₀ ≫ S₁) (κ ≫ κ') Φ Φ'' := by
  obtain ⟨Ψ, hΨ, e⟩ := h
  obtain ⟨Ψ', hΨ', e'⟩ := h'
  have h₁ : Φ' ≫ P = Ψ' := (cancel_mono L''.ι).1 (by rw [hΨ', Category.assoc, hP])
  refine ⟨Ψ ≫ P, by rw [Category.assoc, hP, reassoc_of% hΨ, ← Functor.map_comp],
    AreNaturallyEquivalent.trans ?_ (by simpa only [Category.assoc] using e'.comp_left κ)⟩
  simpa only [Category.assoc, h₁] using e.comp_right P

/-- The square keeps commuting when the second family is replaced by an equivalent one. -/
theorem commutesWithPostcomposition_congr_right [Quasicategory (L' : SSet.{u})]
    {Φ₁ : T' ⟶ (L' : SSet.{u})} (e : AreNaturallyEquivalent Φ' Φ₁)
    (h : CommutesWithPostcomposition S₀ κ Φ Φ') : CommutesWithPostcomposition S₀ κ Φ Φ₁ := by
  obtain ⟨Ψ, hΨ, e'⟩ := h
  exact ⟨Ψ, hΨ, e'.trans (e.comp_left κ)⟩

/-- The square keeps commuting when the first family is replaced by an equivalent one. -/
theorem commutesWithPostcomposition_congr_left [Quasicategory (L' : SSet.{u})]
    (P : (L : SSet.{u}) ⟶ (L' : SSet.{u})) (hP : P ≫ L'.ι = L.ι ≫ (ihom K).map S₀)
    {Φ₁ : T ⟶ (L : SSet.{u})} (e : AreNaturallyEquivalent Φ Φ₁)
    (h : CommutesWithPostcomposition S₀ κ Φ Φ') : CommutesWithPostcomposition S₀ κ Φ₁ Φ' := by
  obtain ⟨Ψ, hΨ, e'⟩ := h
  obtain rfl : Ψ = Φ ≫ P := (cancel_mono L'.ι).1 (by rw [hΨ, Category.assoc, hP])
  exact ⟨Φ₁ ≫ P, by rw [Category.assoc, hP], (e.comp_right P).symm.trans e'⟩

/-- The square keeps commuting when the map of parameters is replaced by an equivalent one. -/
theorem commutesWithPostcomposition_congr_param [Quasicategory (L' : SSet.{u})] {κ₁ : T ⟶ T'}
    (e : AreNaturallyEquivalent κ κ₁) (h : CommutesWithPostcomposition S₀ κ Φ Φ') :
    CommutesWithPostcomposition S₀ κ₁ Φ Φ' := by
  obtain ⟨Ψ, hΨ, e'⟩ := h
  exact ⟨Ψ, hΨ, e'.trans (e.comp_right Φ')⟩

end InfinityCat.InducedModuleMapSanity
