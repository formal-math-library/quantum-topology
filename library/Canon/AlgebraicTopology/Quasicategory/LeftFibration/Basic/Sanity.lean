import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

namespace SSet

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

/-- A left fibration lifts against `Λ[1, 0] ⟶ Δ[1]`: edges lift from a given source.
Catalogue: ht-def-left-fibration. -/
theorem hasLiftingProperty_horn_one_zero {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p) :
    HasLiftingProperty Λ[1, 0].ι p :=
  hp _ (leftHornInclusions.intro (n := 0) 0 (by decide))

/-- Every left fibration is an inner fibration.
Catalogue: ht-def-left-fibration. -/
theorem leftFibrations_le_innerFibrations : leftFibrations.{u} ≤ innerFibrations :=
  MorphismProperty.antitone_rlp fun _ _ _ h => by
    cases h with
    | intro i _ hn => exact leftHornInclusions.intro i hn

/-- The horns `Λ[1, 0]` and `Λ[2, 1]` are left horns.
Catalogue: ht-def-left-fibration. -/
theorem leftHornInclusions_one :
    leftHornInclusions.{u} Λ[1, 0].ι ∧ leftHornInclusions.{u} Λ[2, 1].ι :=
  ⟨leftHornInclusions.intro (n := 0) 0 (by decide), leftHornInclusions.intro (n := 1) 1 (by decide)⟩

/-- Different horns are different. -/
theorem horn_injective {n : ℕ} {i j : Fin (n + 2)} (h : horn.{u} (n + 1) i = horn (n + 1) j) :
    i = j := by
  by_contra hij
  have hx : stdSimplex.objEquiv.symm (SimplexCategory.δ i) ∈ (horn.{u} (n + 1) j).obj (op ⦋n⦌) :=
    (mem_horn_iff_notMem_range ..).2 ⟨i, hij, fun ⟨k, hk⟩ => Fin.succAbove_ne i k hk⟩
  rw [← h, mem_horn_iff_notMem_range] at hx
  obtain ⟨k, hk, hk'⟩ := hx
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
  exact hk' ⟨l, hl⟩

/-- The left horns are the horns `Λ[n, i]` with `0 ≤ i < n`, in all dimensions. -/
theorem leftHornInclusions_horn_iff {n : ℕ} (i : Fin (n + 2)) :
    leftHornInclusions.{u} Λ[n + 1, i].ι ↔ i < Fin.last (n + 1) := by
  refine ⟨fun h => ?_, leftHornInclusions.intro i⟩
  have key {A B : SSet.{u}} {f : A ⟶ B} (hf : leftHornInclusions f) (e : B = Δ[n + 1])
      (hi : Subcomplex.range (f ≫ eqToHom e) = Λ[n + 1, i]) : i < Fin.last (n + 1) := by
    cases hf with | @intro m j hj => ?_
    obtain rfl : m = n := Nat.succ.inj (congrArg SimplexCategory.len
      (SimplexCategory.skeletal ⟨stdSimplex.{u}.preimageIso (eqToIso e)⟩))
    obtain rfl := horn_injective (by simpa using hi)
    exact hj
  exact key h rfl (by simp)

/-- `Λ[1, 0] ⟶ Δ[1]` is the inclusion of vertex `0`. -/
lemma horn_one_zero_ι_eq :
    (horn.{u} 1 0).ι = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m ⟨x, hx⟩
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  rw [mem_horn_iff_notMem_range] at hx
  obtain ⟨j, hj, hjx⟩ := hx
  obtain rfl : j = 1 := by fin_cases j <;> simp_all
  ext k
  have : x k ≠ 1 := fun h => hjx ⟨k, h⟩
  have : x k = 0 := by omega
  exact congrArg Fin.val (this.trans rfl)

/-- The inclusion of vertex `0` into `Δ[1]` is not a left fibration: the edge `0 → 1` of `Δ[1]`
has no lift with source `0`.
Catalogue: ht-def-left-fibration. -/
theorem not_leftFibrations_stdSimplex_δ_one :
    ¬ leftFibrations.{u} (stdSimplex.δ (1 : Fin 2)) := by
  intro h
  have hl := h _ (leftHornInclusions.intro (n := 0) 0 (by decide))
  have sq : CommSq (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (horn.{u} 1 0).ι
      (stdSimplex.δ (1 : Fin 2)) (𝟙 _) := ⟨by
    rw [horn_one_zero_ι_eq, SSet.const_comp, Category.comp_id, stdSimplex.δ_one_eq_const]
    rfl⟩
  have hfac := sq.fac_right
  obtain ⟨f, hf⟩ := stdSimplex.{u}.map_surjective sq.lift
  rw [← hf] at hfac
  have h2 : SimplexCategory.Hom.toOrderHom (f ≫ SimplexCategory.δ 1) 1
      = SimplexCategory.Hom.toOrderHom (𝟙 (SimplexCategory.mk 1)) 1 := by
    have : stdSimplex.{u}.map (f ≫ SimplexCategory.δ 1) = stdSimplex.map (𝟙 _) :=
      (Functor.map_comp stdSimplex f (SimplexCategory.δ 1)).trans
        (hfac.trans (CategoryTheory.Functor.map_id stdSimplex _).symm)
    rw [stdSimplex.{u}.map_injective this]
  revert h2
  generalize f.toOrderHom 1 = a
  simp [SimplexCategory.δ]

/-- Identities are left fibrations.
Catalogue: ht-def-left-fibration. -/
theorem leftFibrations_id (C : SSet.{u}) : leftFibrations.{u} (𝟙 C) :=
  MorphismProperty.rlp_of_isIso _ _

/-- The inclusion of vertex `1` into `Δ[1]` is a left fibration, although it is no Kan fibration:
an edge of `Δ[1]` that starts at `1` is degenerate. -/
theorem leftFibrations_stdSimplex_δ_zero :
    leftFibrations.{u} (stdSimplex.δ (0 : Fin 2)) := by
  intro A B j hj
  cases hj with | @intro n i hi => ?_
  refine ⟨fun {top v} sq => ?_⟩
  obtain ⟨f, rfl⟩ := stdSimplex.{u}.map_surjective v
  have hmem : stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2)) ∈ (horn (n + 1) i).obj _ := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨Fin.last (n + 1), hi.ne', ?_⟩
    rintro ⟨k, hk⟩
    exact (Fin.last_pos' (n := n + 1)).ne hk
  have h0 : f.toOrderHom 0 = 1 := by
    have := congr_fun (congr_arg (fun t => t.app _) sq.w.symm) ⟨_, hmem⟩
    have e : top.app _ ⟨_, hmem⟩ = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change (stdSimplex.map f).app _ (stdSimplex.obj₀Equiv.symm 0) =
      (stdSimplex.δ 0).app _ (top.app _ ⟨_, hmem⟩) at this
    rw [e] at this
    exact congrArg (fun t => stdSimplex.obj₀Equiv t) this
  refine ⟨⟨⟨stdSimplex.map (SimplexCategory.const _ ⦋0⦌ 0),
    stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩
  refine (Functor.map_comp stdSimplex _ (SimplexCategory.δ 0)).symm.trans (congrArg _ ?_)
  ext k : 3
  have := f.toOrderHom.monotone (Fin.zero_le k)
  rw [h0] at this
  show SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (0 : Fin 2)) 0 = _
  exact (Fin.eq_of_val_eq (le_antisymm (Nat.le_of_lt_succ (f.toOrderHom k).isLt) this)).symm

/-- Left fibrations compose. -/
theorem leftFibrations_comp {X Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z} (hp : leftFibrations p)
    (hq : leftFibrations q) : leftFibrations (p ≫ q) :=
  MorphismProperty.comp_mem (W := leftHornInclusions.rlp) p q hp hq

/-- The base change of a left fibration is a left fibration. -/
theorem leftFibrations_of_isPullback {X Y X' Y' : SSet.{u}} {g : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {f : Y' ⟶ Y} (h : IsPullback g p' p f) (hp : leftFibrations p) :
    leftFibrations p' :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h hp

/-- A trivial fibration is a left fibration. -/
theorem rlp_monomorphisms_le_leftFibrations :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ≤ leftFibrations :=
  MorphismProperty.antitone_rlp fun A B j h => by
    cases h with
    | intro i hi => exact inferInstanceAs (Mono _)

/-- A Kan fibration is a left fibration; the converse fails
(`SSet.not_hasLiftingProperty_horn_one_one`). -/
theorem rlp_J_le_leftFibrations : modelCategoryQuillen.J.{u}.rlp ≤ leftFibrations :=
  MorphismProperty.antitone_rlp fun A B j h => by
    cases h with
    | intro i hi => exact modelCategoryQuillen.horn_ι_mem_J _ _

/-- The projection `S × K ⟶ S` is a left fibration when `K` is a Kan complex. -/
theorem leftFibrations_fst (S K : SSet.{u}) [KanComplex K] : leftFibrations (fst S K) := by
  intro A B i hi
  cases hi with
  | intro j hj =>
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨k, hk⟩ := KanComplex.hornFilling (a ≫ snd S K)
    exact ⟨⟨⟨lift b k, CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst]; exact sq.w.symm)
      (by rw [Category.assoc, lift_snd, ← hk]), lift_fst _ _⟩⟩⟩

/-- The inclusion of vertex `1` into `Δ[1]` has no lifts against the right horn `Λ[1, 1]`, so it
is a left fibration which is no Kan fibration. -/
theorem not_hasLiftingProperty_horn_one_one :
    ¬ HasLiftingProperty (horn.{u} 1 1).ι (stdSimplex.δ (0 : Fin 2)) := by
  intro hl
  have hh : (horn.{u} 1 1).ι = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
    ext m ⟨x, hx⟩
    induction m using Opposite.rec with | op m => ?_
    induction m using SimplexCategory.rec with | _ d => ?_
    rw [mem_horn_iff_notMem_range] at hx
    obtain ⟨j, hj, hjx⟩ := hx
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    ext k
    have : x k ≠ 0 := fun h => hjx ⟨k, h⟩
    have : x k = 1 := by omega
    exact congrArg Fin.val (this.trans rfl)
  have sq : CommSq (stdSimplex.isTerminalObj₀.from _) (horn.{u} 1 1).ι
      (stdSimplex.δ (0 : Fin 2)) (𝟙 _) := ⟨by rw [Category.comp_id, hh]⟩
  have hfac := sq.fac_right
  obtain ⟨f, hf⟩ := stdSimplex.{u}.map_surjective sq.lift
  rw [← hf] at hfac
  have h2 : SimplexCategory.Hom.toOrderHom (f ≫ SimplexCategory.δ 0) 0
      = SimplexCategory.Hom.toOrderHom (𝟙 (SimplexCategory.mk 1)) 0 := by
    have : stdSimplex.{u}.map (f ≫ SimplexCategory.δ 0) = stdSimplex.map (𝟙 _) :=
      (Functor.map_comp stdSimplex f (SimplexCategory.δ 0)).trans
        (hfac.trans (CategoryTheory.Functor.map_id stdSimplex _).symm)
    rw [stdSimplex.{u}.map_injective this]
  revert h2
  generalize f.toOrderHom 0 = a
  simp [SimplexCategory.δ]

/-- The right horn `Λ[1, 1]` is no left horn. -/
theorem not_leftHornInclusions_one_one : ¬ leftHornInclusions.{u} Λ[1, 1].ι := fun h =>
  not_hasLiftingProperty_horn_one_one (leftFibrations_stdSimplex_δ_zero _ h)

end SSet

namespace SSet.OverSHomSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

/-- There are no maps over `Δ[1]` between its two ends. -/
theorem isEmpty_overSHom_ends :
    IsEmpty ((overSHom
      (Over.mk (SSet.const.{u} (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      (Over.mk (SSet.const.{u} (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) _⦋0⦌) := by
  refine ⟨fun σ => ?_⟩
  have h := ConcreteCategory.congr_hom (σ.2 (op ⦋0⦌) (𝟙 _)) (stdSimplex.obj₀Equiv.symm 0)
  have h' : (1 : Fin 2) = 0 := congrArg stdSimplex.obj₀Equiv h
  exact absurd h' (by decide)

/-- Over a point a simplex of the space of maps is any simplex of the simplicial set of maps. -/
theorem overSHomFibre_point {X Y : Over (Δ[0] : SSet.{u})} {n : SimplexCategoryᵒᵖ}
    (σ : (SimplicialCategory.sHom X.left Y.left).obj n) :
    σ ∈ (overSHomFibre X Y).obj n := fun m f => by
  ext x
  exact stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- An `n`-simplex of the space of maps over `C` is a map `X × Δ[n] ⟶ Y` over `C`. -/
theorem exists_simplexEquiv {C : SSet.{u}} (X Y : Over C) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((overSHom X Y).obj n ≃
      {h : X.left ⊗ SSet.stdSimplex.obj n.unop ⟶ Y.left //
        h ≫ Y.hom = fst _ _ ≫ X.hom}) :=
  ⟨{toFun a := ⟨{
        app m := ↾fun z ↦ a.1.app m (stdSimplex.objEquiv z.2).op z.1
        naturality m k g := by
          ext ⟨x, t⟩
          exact ConcreteCategory.congr_hom (a.1.naturality g (stdSimplex.objEquiv t).op) x }, by
      ext m z
      exact ConcreteCategory.congr_hom (a.2 m (stdSimplex.objEquiv z.2).op) z.1⟩
    invFun h := ⟨{
        app m f := ↾fun x ↦ h.1.app m
          ((x, stdSimplex.objEquiv.symm f.unop) : (X.left ⊗ stdSimplex.obj n.unop).obj m)
        naturality g f := by
          ext x
          exact NatTrans.naturality_apply h.1 g
            ((x, stdSimplex.objEquiv.symm f.unop) : (X.left ⊗ stdSimplex.obj n.unop).obj _) },
      fun m f ↦ by
        ext x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h.2 m)
          ((x, stdSimplex.objEquiv.symm f.unop) : (X.left ⊗ stdSimplex.obj n.unop).obj m)⟩
    left_inv a := Subtype.ext (Functor.HomObj.ext (by
      funext m f
      ext x
      rfl))
    right_inv h := Subtype.ext (by
      ext m z
      rfl) }⟩

/-- Into `C` itself there is exactly one map over `C`, in every degree. -/
theorem subsingleton_overSHom_id {C : SSet.{u}} (X : Over C) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((overSHom X (Over.mk (𝟙 C))).obj n) := by
  constructor
  intro a b
  apply Subtype.ext
  apply Functor.HomObj.ext
  funext m f
  exact (a.2 m f).trans (b.2 m f).symm

/-- Into `C` itself there is a map over `C`, in every degree. -/
theorem nonempty_overSHom_id {C : SSet.{u}} (X : Over C) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((overSHom X (Over.mk (𝟙 C))).obj n) :=
  ⟨⟨{ app m _ := X.hom.app m }, fun _ _ ↦ rfl⟩⟩

/-- The maps over `C` out of a vertex `c` are the fibre over `c`. -/
theorem exists_pointEquiv {C : SSet.{u}} (c : C _⦋0⦌) (Y : Over C) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((overSHom (Over.mk (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) Y).obj n ≃
      {y : Y.left.obj n // Y.hom.app n y = C.map (n.unop.const ⦋0⦌ 0).op c}) :=
  ⟨{toFun a := ⟨(a.1.app n (𝟙 _)) (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0)), by
      exact ConcreteCategory.congr_hom (a.2 n (𝟙 _)) _⟩
    invFun y := ⟨{
        app m f := ↾fun _ ↦ Y.left.map f y.1
        naturality g f := by
          ext x
          exact Functor.map_comp_apply Y.left f g y.1 },
      fun m f ↦ by
        ext x
        exact (NatTrans.naturality_apply Y.hom f y.1).trans ((congrArg (C.map f) y.2).trans
          (Functor.map_comp_apply C (n.unop.const ⦋0⦌ 0).op f c).symm)⟩
    left_inv a := Subtype.ext (Functor.HomObj.ext (by
      funext m f
      ext x
      have h := ConcreteCategory.congr_hom (a.1.naturality f (𝟙 n))
        (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0))
      refine Eq.trans h.symm ?_
      have e : (Δ[0] : SSet.{u}).map f (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0)) = x :=
        stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      exact congrArg₂ (fun k z => (a.1.app m k) z) (Category.id_comp f) e))
    right_inv y := Subtype.ext (Functor.map_id_apply Y.left n y.1) }⟩

end SSet.OverSHomSanity
