import Canon.AlgebraicGeometry.RanSpace.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas

universe u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial

noncomputable section

namespace AlgebraicGeometry.Prestack.RanSpaceSanity

open AffineScheme

/-- `R_red` is reduced. -/
theorem isReduced_ringReduction (R : CommRingCat.{u}) :
    _root_.IsReduced (CommRingCat.reduction.obj R) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- For a reduced ring, `R → R_red` is an isomorphism. -/
theorem isIso_toReduction_of_isReduced (R : CommRingCat.{u}) [_root_.IsReduced R] :
    IsIso (CommRingCat.toReduction.app R) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, Ideal.Quotient.mk_surjective⟩
  rw [RingHom.injective_iff_ker_eq_bot,
    show RingHom.ker (CommRingCat.toReduction.app R).hom = nilradical R from Ideal.mk_ker,
    nilradical_eq_zero]
  rfl

/-- For a reduced affine `S`, `S_red → S` is an isomorphism. -/
theorem isIso_fromReduction_of_isReduced (S : AffineScheme.{u})
    [_root_.IsReduced (AffineScheme.equivCommRingCat.functor.obj S).unop] :
    IsIso (AffineScheme.fromReduction.app S) := by
  have := isIso_toReduction_of_isReduced (AffineScheme.equivCommRingCat.functor.obj S).unop
  have e : AffineScheme.fromReduction.app S =
      AffineScheme.equivCommRingCat.inverse.map
          (CommRingCat.toReduction.app (AffineScheme.equivCommRingCat.functor.obj S).unop).op ≫
        AffineScheme.equivCommRingCat.unitIso.inv.app S :=
    rfl
  rw [e]
  have h2 := (AffineScheme.equivCommRingCat.inverse.mapIso
    (asIso (CommRingCat.toReduction.app
      (AffineScheme.equivCommRingCat.functor.obj S).unop)).op).isIso_hom
  exact IsIso.comp_isIso' h2 inferInstance

/-- `(S_red)_red → S_red` is an isomorphism. -/
theorem isIso_fromReduction_reduction (S : AffineScheme.{u}) :
    IsIso (AffineScheme.fromReduction.app (AffineScheme.reduction.obj S)) := by
  let Q := CommRingCat.reduction.obj (AffineScheme.equivCommRingCat.functor.obj S).unop
  have hQ : _root_.IsReduced Q := isReduced_ringReduction _
  have : _root_.IsReduced
      (AffineScheme.equivCommRingCat.functor.obj (AffineScheme.reduction.obj S)).unop := by
    let e := AffineScheme.equivCommRingCat.counitIso.app (op Q)
    have : _root_.IsReduced ((𝟭 CommRingCatᵒᵖ).obj (op Q)).unop := hQ
    exact isReduced_of_injective (e.inv.unop).hom
      ((ConcreteCategory.isIso_iff_bijective _).mp (inferInstance : IsIso e.inv.unop)).1
  exact isIso_fromReduction_of_isReduced _

/-- `S_red → S` is a monomorphism of affine schemes (`R → R_red` is surjective). -/
theorem mono_fromReduction (S : AffineScheme.{u}) : Mono (AffineScheme.fromReduction.app S) := by
  have : Epi (CommRingCat.toReduction.app (AffineScheme.equivCommRingCat.functor.obj S).unop) :=
    ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
  change Mono (AffineScheme.equivCommRingCat.inverse.map
      (CommRingCat.toReduction.app (AffineScheme.equivCommRingCat.functor.obj S).unop).op ≫
        AffineScheme.equivCommRingCat.unitIso.inv.app S)
  infer_instance

/-- `(S_red → S)_red = ((S_red)_red → S_red)`. -/
theorem reduction_map_fromReduction (S : AffineScheme.{u}) :
    AffineScheme.reduction.map (AffineScheme.fromReduction.app S) =
      AffineScheme.fromReduction.app (AffineScheme.reduction.obj S) := by
  have := mono_fromReduction S
  exact (cancel_mono (AffineScheme.fromReduction.app S)).1
    (AffineScheme.fromReduction.naturality (AffineScheme.fromReduction.app S))

/-- The object `(S_red, (S_red ↪ S) ≫ σ)` over `B` and its map to `(S, σ)`. -/
def toRedOver {B : Scheme.{u}} (S : AffineOver B) :
    CostructuredArrow.mk (forgetToScheme.map (fromReduction.app S.left) ≫ S.hom) ⟶ S :=
  CostructuredArrow.homMk (fromReduction.app S.left) rfl

/-- Restriction of reduced points along `S_red ↪ S` over `B` is bijective. -/
theorem bijective_redPointsOver_map {X B : Scheme.{u}} (p : X ⟶ B) (S : AffineOver B) :
    Function.Bijective ((redPointsOver p).map (toRedOver S).op) := by
  have : IsIso (reduction.map (fromReduction.app S.left)) := by
    rw [reduction_map_fromReduction]; exact isIso_fromReduction_reduction _
  refine ⟨fun a b h => Subtype.ext ((cancel_epi
      (forgetToScheme.map (reduction.map (fromReduction.app S.left)))).1
        (congrArg Subtype.val h)), fun b => ⟨⟨inv (forgetToScheme.map
      (reduction.map (fromReduction.app S.left))) ≫ b.1, ?_⟩, Subtype.ext ?_⟩⟩
  · rw [Category.assoc, b.2]
    change inv (forgetToScheme.map (reduction.map (fromReduction.app S.left))) ≫
      forgetToScheme.map (fromReduction.app (reduction.obj S.left)) ≫
        forgetToScheme.map (fromReduction.app S.left) ≫ S.hom = _
    rw [← reduction_map_fromReduction, IsIso.inv_hom_id_assoc]
  · change forgetToScheme.map (reduction.map (fromReduction.app S.left)) ≫
      inv (forgetToScheme.map (reduction.map (fromReduction.app S.left))) ≫ b.1 = b.1
    rw [IsIso.hom_inv_id_assoc]

/-- Characterisation: `Ran X` over `B` is de Rham, `Ran X(S, σ) → Ran X(S_red, σ|_{S_red})` is a
bijection (the source's `Ran X → (Ran X)_dR` is an isomorphism).
Catalogue: rt-def-ran-space. -/
theorem bijective_ran_map_toRedOver {X B : Scheme.{u}} (p : X ⟶ B) (S : AffineOver B) :
    Function.Bijective ((ran p).map (toRedOver S).op) := by
  have : IsIso ((redPointsOver p).map (toRedOver S).op) :=
    (isIso_iff_bijective _).2 (bijective_redPointsOver_map p S)
  exact (isIso_iff_bijective _).1 (inferInstanceAs
    (IsIso (nonemptyFiniteSubsets.map ((redPointsOver p).map (toRedOver S).op))))

/-- Degenerate: `Ran(pt) = pt` over the base, every `Ran(B → B)(S, σ)` is a single point.
Catalogue: rt-def-ran-space. -/
theorem ran_id_unique (B : Scheme.{u}) (S : AffineOver B) :
    Nonempty (Unique ((ran (𝟙 B)).obj (op S))) := by
  have : Subsingleton ((redPointsOver (𝟙 B)).obj (op S)) := ⟨fun a b => Subtype.ext
    (((Category.comp_id a.1).symm.trans (a.2.trans b.2.symm)).trans (Category.comp_id b.1))⟩
  let a₀ : (redPointsOver (𝟙 B)).obj (op S) :=
    ⟨forgetToScheme.map (fromReduction.app S.left) ≫ S.hom, Category.comp_id _⟩
  refine ⟨{ default := ⟨{a₀}, Set.finite_singleton _, Set.singleton_nonempty _⟩
            uniq := fun x => Subtype.ext (Set.ext fun b =>
              ⟨fun _ => Set.mem_singleton_iff.2 (Subsingleton.elim _ _), fun _ => ?_⟩) }⟩
  obtain ⟨c, hc⟩ := x.2.2
  exact Subsingleton.elim c b ▸ hc

/-- Characterisation: the union map is commutative, `x ∪ y = y ∪ x` (both Ran spaces).
Catalogue: rt-con-union-map-ran-space. -/
theorem finiteSubsetsUnion_comm {C : Type*} [Category C] (P : C ⥤ Type u) (S : C)
    (x y : (P ⋙ nonemptyFiniteSubsets).obj S) :
    (finiteSubsetsUnion P).app S (x, y) = (finiteSubsetsUnion P).app S (y, x) :=
  Subtype.ext (Set.union_comm _ _)

/-- Characterisation: the union map is idempotent, `x ∪ x = x` (the semigroup is a semilattice).
Catalogue: rt-con-union-map-ran-space. -/
theorem finiteSubsetsUnion_self {C : Type*} [Category C] (P : C ⥤ Type u) (S : C)
    (x : (P ⋙ nonemptyFiniteSubsets).obj S) : (finiteSubsetsUnion P).app S (x, x) = x :=
  Subtype.ext (Set.union_self _)

/-- Characterisation: the union map is associative, `(x ∪ y) ∪ z = x ∪ (y ∪ z)`.
Catalogue: rt-con-union-map-ran-space. -/
theorem finiteSubsetsUnion_assoc {C : Type*} [Category C] (P : C ⥤ Type u) (S : C)
    (x y z : (P ⋙ nonemptyFiniteSubsets).obj S) :
    (finiteSubsetsUnion P).app S ((finiteSubsetsUnion P).app S (x, y), z) =
      (finiteSubsetsUnion P).app S (x, (finiteSubsetsUnion P).app S (y, z)) :=
  Subtype.ext (Set.union_assoc _ _ _)

/-- Degenerate: the union is non-unital; when there are two distinct points over `S`, no `e`
satisfies `e ∪ x = x` for all `x`.
Catalogue: rt-con-union-map-ran-space. -/
theorem not_exists_unit_finiteSubsetsUnion {C : Type*} [Category C] (P : C ⥤ Type u) (S : C)
    (a b : P.obj S) (hab : a ≠ b) :
    ¬ ∃ e, ∀ x, (finiteSubsetsUnion P).app S (e, x) = x := by
  rintro ⟨e, he⟩
  obtain ⟨c, hc⟩ := e.2.2
  have h1 : e.1 ∪ {a} = {a} :=
    congrArg Subtype.val (he ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a⟩)
  have h2 : e.1 ∪ {b} = {b} :=
    congrArg Subtype.val (he ⟨{b}, Set.finite_singleton b, Set.singleton_nonempty b⟩)
  have ha : c ∈ ({a} : Set (P.obj S)) := h1 ▸ Or.inl hc
  have hb : c ∈ ({b} : Set (P.obj S)) := h2 ▸ Or.inl hc
  exact hab ((Set.mem_singleton_iff.1 ha).symm.trans (Set.mem_singleton_iff.1 hb))

/-- Characterisation: for a point `(x ⊆ y)` of `Ran⊆`, `x ∪ y = y`.
Catalogue: rt-con-diagonal-map-diag-ran-ran-base-change-squares-jet-spaces. -/
theorem ranUnion_eq_snd {X B : Scheme.{u}} (p : X ⟶ B) (S : (AffineOver B)ᵒᵖ)
    (q : (ranSubset p).toFunctor.obj S) : (ranUnion p).app S q.1 = q.1.2 :=
  Subtype.ext (Set.union_eq_right.2 q.2)

/-- Characterisation: `(x ⊆ x ∪ y)` is a point of `Ran⊆`.
Catalogue: rt-con-diagonal-map-diag-ran-ran-base-change-squares-jet-spaces. -/
theorem mem_ranSubset_union {X B : Scheme.{u}} (p : X ⟶ B) (S : (AffineOver B)ᵒᵖ)
    (x y : (ran p).obj S) : (x, (ranUnion p).app S (x, y)) ∈ (ranSubset p).obj S :=
  Set.subset_union_left

/-- Characterisation: a point `(x ⊆ y)` of `Ran⊆` is in the image of `diag` iff `x = y`.
Catalogue: rt-con-diagonal-map-diag-ran-ran-base-change-squares-jet-spaces. -/
theorem exists_ranDiag_iff {X B : Scheme.{u}} (p : X ⟶ B) (S : (AffineOver B)ᵒᵖ)
    (q : (ranSubset p).toFunctor.obj S) :
    (∃ x, (ranDiag p).app S x = q) ↔ q.1.1 = q.1.2 := by
  refine ⟨?_, fun h => ⟨q.1.1, Subtype.ext (Prod.ext rfl h)⟩⟩
  rintro ⟨x, rfl⟩
  rfl

/-- Degenerate: for `X = B` (`Ran = pt`), `diag : Ran → Ran⊆` is an isomorphism.
Catalogue: rt-con-diagonal-map-diag-ran-ran-base-change-squares-jet-spaces. -/
theorem isIso_ranDiag_id (B : Scheme.{u}) : IsIso (ranDiag (𝟙 B)) := by
  have h : ∀ S, IsIso ((ranDiag (𝟙 B)).app S) := by
    rintro ⟨S⟩
    obtain ⟨hU⟩ := ran_id_unique B S
    rw [isIso_iff_bijective]
    exact ⟨fun x y _ => Subsingleton.elim x y,
      fun q => ⟨q.1.1, Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Characterisation: enlarging the poles shrinks the domain, `x ⊆ y → U_y ⊆ U_x`.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
theorem ratDomain_antitone {X B : Scheme.{u}} {p : X ⟶ B} {S : AffineOver B}
    {x y : (ranPoints p).obj (op S)} (h : x.1 ⊆ y.1) : ratDomain y ≤ ratDomain x :=
  SetLike.coe_subset_coe.1
    (Set.compl_subset_compl.2 (closure_mono (Set.biUnion_subset_biUnion_left h)))

/-- Characterisation: `U_x` misses the graph of every point of `x`.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
theorem ranGraph_not_mem_ratDomain {X B : Scheme.{u}} {p : X ⟶ B} {S : AffineOver B}
    (x : (ranPoints p).obj (op S)) {a : (pointsOver p).obj (op S)} (ha : a ∈ x.1)
    (s : forgetToScheme.obj S.left) : ranGraph a s ∉ ratDomain x :=
  fun hs => hs (subset_closure (Set.mem_biUnion ha ⟨s, rfl⟩))

/-- Two points of `Maps(X, Y)^rat_{Ran X}` agree when the poles agree and the maps agree
on the common domain. -/
theorem ratPoint_ext {X B : Scheme.{u}} {p : X ⟶ B} {Y : Over B} {S : AffineOver B}
    {m m' : RatPoint p Y S} (h : m.1 = m'.1)
    (h2 : (pullback S.hom p).homOfLE (le_of_eq (congrArg ratDomain h)) ≫ m'.2.1 = m.2.1) :
    m = m' := by
  obtain ⟨x, f, hf⟩ := m
  obtain ⟨x', f', hf'⟩ := m'
  obtain rfl : x = x' := h
  obtain rfl : f' = f := by simpa using h2
  rfl

/-- For `Y = pt` (`Y = B` over `B`), `f : Maps(X, Y)^rat_{Ran X} → Ran X` is bijective
on points: the map `U_x → B` over `B` is unique.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
theorem bijective_ratToRan_app_id {X B : Scheme.{u}} (p : X ⟶ B) [IsSeparated p]
    (S : AffineOver B) : Function.Bijective ((ratToRan p (Over.mk (𝟙 B))).app (op S)) := by
  refine ⟨fun m m' h => ?_, fun x => ⟨⟨x, ⟨(ratDomain x).ι ≫ pullback.fst S.hom p ≫ S.hom,
    Category.comp_id _⟩⟩, rfl⟩⟩
  obtain ⟨x, f, hf⟩ := m
  obtain ⟨x', f', hf'⟩ := m'
  obtain rfl : x = x' := h
  obtain rfl : f = f' := by simpa using hf.trans hf'.symm
  rfl

/-- For `Y = pt`, `Maps(X, Y)^rat_{Ran X} = Ran X` and `f` is an isomorphism.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
theorem isIso_ratToRan_id {X B : Scheme.{u}} (p : X ⟶ B) [IsSeparated p] :
    IsIso (ratToRan p (Over.mk (𝟙 B))) := by
  have h : ∀ S, IsIso ((ratToRan p (Over.mk (𝟙 B))).app S) := fun S =>
    (isIso_iff_bijective _).2 (bijective_ratToRan_app_id p S.unop)
  exact NatIso.isIso_of_isIso_app _

section Unital

variable {X B : Scheme.{u}} {p : X ⟶ B} [IsSeparated p] {Y : Over B}

/-- Characterisation: the map of `y · (x, f)` is `f` restricted to `U_{y ∪ x}`.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
theorem act_snd (U : ratMaps.UnitalStructure p Y) (S : AffineOver B)
    (y : (ranPoints p).obj (op S)) (m : RatPoint p Y S) :
    (U.act.app (op S) (y, m)).2.1 = (pullback S.hom p).homOfLE (by
      rw [U.fst_act]; exact ratDomain_antitone Set.subset_union_right) ≫ m.2.1 := by
  have hle : ratDomain (U.act.app (op S) (y, m)).1 ≤
      ratDomain (U.act.app (op S) (y, m)).1 ⊓ ratDomain m.1 :=
    le_inf le_rfl (by rw [U.fst_act]; exact ratDomain_antitone Set.subset_union_right)
  calc (U.act.app (op S) (y, m)).2.1
      = 𝟙 _ ≫ (U.act.app (op S) (y, m)).2.1 := (Category.id_comp _).symm
    _ = (pullback S.hom p).homOfLE (hle.trans inf_le_left) ≫ (U.act.app (op S) (y, m)).2.1 :=
        congrArg (· ≫ (U.act.app (op S) (y, m)).2.1) (Scheme.homOfLE_rfl _ _).symm
    _ = (pullback S.hom p).homOfLE hle ≫ (pullback S.hom p).homOfLE inf_le_left ≫
          (U.act.app (op S) (y, m)).2.1 := (Scheme.homOfLE_homOfLE_assoc _ _ _ _).symm
    _ = (pullback S.hom p).homOfLE hle ≫ (pullback S.hom p).homOfLE inf_le_right ≫ m.2.1 :=
        congrArg ((pullback S.hom p).homOfLE hle ≫ ·) (U.act_agree S y m)
    _ = _ := Scheme.homOfLE_homOfLE_assoc _ _ _ _

/-- Characterisation: the action is associative, `y · (z · m) = (y ∪ z) · m`.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
theorem act_assoc (U : ratMaps.UnitalStructure p Y) (S : AffineOver B)
    (y z : (ranPoints p).obj (op S)) (m : RatPoint p Y S) :
    U.act.app (op S) (y, U.act.app (op S) (z, m)) =
      U.act.app (op S) ((ranPointsUnion p).app (op S) (y, z), m) := by
  have h : (U.act.app (op S) (y, U.act.app (op S) (z, m))).1 =
      (U.act.app (op S) ((ranPointsUnion p).app (op S) (y, z), m)).1 :=
    (U.fst_act S y (U.act.app (op S) (z, m))).trans (Eq.trans (Subtype.ext (by
      show y.1 ∪ (U.act.app (op S) (z, m)).1.1 = (y.1 ∪ z.1) ∪ m.1.1
      rw [U.fst_act]
      exact (Set.union_assoc _ _ _).symm)) (U.fst_act S _ m).symm)
  refine ratPoint_ext h (((congrArg (_ ≫ ·) (act_snd U S _ m)).trans
    (Scheme.homOfLE_homOfLE_assoc _ _ _ _)).trans ?_)
  refine Eq.trans ?_ (act_snd U S y _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (act_snd U S z m)).symm
  exact (Scheme.homOfLE_homOfLE_assoc _ _ _ _).symm

/-- Characterisation: the unital structure is unique, any two have the same action.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
theorem act_eq (U V : ratMaps.UnitalStructure p Y) : U.act = V.act := by
  ext S q
  obtain ⟨y, m⟩ := q
  refine ratPoint_ext ((U.fst_act S.unop y m).trans (V.fst_act S.unop y m).symm)
    (((congrArg (_ ≫ ·) (act_snd V S.unop y m)).trans
      (Scheme.homOfLE_homOfLE_assoc _ _ _ _)).trans (act_snd U S.unop y m).symm)

end Unital

/-- Degenerate: for `Y = pt` (`Y = B` over `B`), where `f : Maps(X, Y)^rat_{Ran X} → Ran X` is an
isomorphism (`isIso_ratToRan_id`), the action `ratAct` is the union `ranPointsUnion` of `Ran X`
transported along `f`.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
theorem ratAct_id_eq {X B : Scheme.{u}} (p : X ⟶ B) [IsSeparated p] :
    haveI := isIso_ratToRan_id p
    ratAct p (Over.mk (𝟙 B)) =
      ((ranPoints p ◁ ratToRan p (Over.mk (𝟙 B))) ≫ ranPointsUnion p) ≫
        inv (ratToRan p (Over.mk (𝟙 B))) := by
  have := isIso_ratToRan_id p
  rw [IsIso.eq_comp_inv]
  ext S q
  rfl

/-- The injection `[0] ↪ [1]`, `0 ↦ i`. -/
def d01 (i : Fin 2) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (fun _ => i) fun a b h => absurd h (by
      rw [Fin.subsingleton_iff_le_one.mpr (by simp) |>.elim a b]; exact lt_irrefl _))

/-- Characterisation: the level-1 face of `ratBar` along `0 ↦ 1` is the projection
`Ran X × Maps(X, Y)^rat_{Ran X} → Maps(X, Y)^rat_{Ran X}`.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
theorem ratBar_face_proj {X B : Scheme.{u}} (p : X ⟶ B) [IsSeparated p] (Y : Over B)
    (S : (AffineOver B)ᵒᵖ) (q : (ratBar p Y).obj (op ⦋1⦌ₛ) |>.obj S) :
    (((ratBar p Y).map (d01 1).op).app S q).2 = q.2 := by
  refine ratPoint_ext (Subtype.ext (Set.union_eq_right.2
    (Set.iUnion₂_subset fun j hj => absurd hj ?_))) rfl
  change ¬ ((1 : ℕ) ≤ (j : ℕ))
  exact not_le.2 j.is_lt

/-- Characterisation: the level-1 face of `ratBar` along `0 ↦ 0` is the action `ratAct`,
`(y; m) ↦ y · m`.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
theorem ratBar_face_act {X B : Scheme.{u}} (p : X ⟶ B) [IsSeparated p] (Y : Over B)
    (S : (AffineOver B)ᵒᵖ) (q : (ratBar p Y).obj (op ⦋1⦌ₛ) |>.obj S) :
    (((ratBar p Y).map (d01 0).op).app S q).2 = (ratAct p Y).app S (q.1 0, q.2) := by
  refine ratPoint_ext (Subtype.ext (congrArg (· ∪ q.2.1.1) (Set.ext fun a =>
    ⟨fun h => ?_, fun h => Set.mem_biUnion (x := (0 : Fin 1)) (Nat.zero_le _) h⟩))) ?_
  · obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 h
    exact Subsingleton.elim j 0 ▸ hj
  · exact Scheme.homOfLE_homOfLE_assoc _ _ _ _

/-- Model: the unital structure on `Maps(𝔸¹_ℤ, 𝔸¹_ℤ)^rat_{Ran 𝔸¹_ℤ}` over `Spec ℤ` (Gaitsgory, The
contractibility of the space of rational maps, §0.6.2, p. 8, with `X = Y = 𝔸¹`), `ratAct`. -/
def unitalAffineLine :
    ratMaps.UnitalStructure (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))))
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))))) :=
  ratUnital _ _

end AlgebraicGeometry.Prestack.RanSpaceSanity

end
