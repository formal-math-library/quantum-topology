import Canon.AlgebraicGeometry.Adic.ValuedRingedSpace
import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Canon.AlgebraicGeometry.Adic.ValuedSpace.TopRinged
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Sheaves.PUnit

/-!
# Tests for the category `(V)` of valued topologically ringed spaces

* Properties: the sections with `|a(x)| < 1` form an open set, morphisms preserve the conditions
  `|a(x)| = 0` and `|a(x)| ≥ 1`, and every stalk is nonzero.
* Examples: the valued points `(pt, R, v)`; the point of `ℚ₂` with the `2`-adic absolute value,
  which has no endomorphism but the identity.
* The category `(V)` over a nonarchimedean field maps to this one (`ValuedSpaceOver`): forget the
  maps from the field and the locality of the stalks.
* A map of topologically ringed spaces that is no morphism: the identity of `(pt, ℤ)` from the
  trivial valuation to the `2`-adic one.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Limits

universe u

namespace AlgebraicGeometry

/-- Characterisation: for `x ∈ U` the sections `a ∈ 𝒪_X(U)` with `|a(x)| < 1` form an open set. -/
theorem ValuedRingedSpace.isOpen_vlt_one (X : ValuedRingedSpace.{u}) (x : X.carrier)
    (U : Opens X.carrier) (hx : x ∈ U) :
    IsOpen {a : X.presheaf.obj (op U) | ¬ (X.valuation x).vle 1
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) U x hx a)} := by
  have h1 : TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) U x hx
      (1 : X.presheaf.obj (op U)) = 1 :=
    (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) U x hx).hom.map_one
  have h := X.isOpen_vlt x U hx 1
  rwa [h1] at h

/-- The support of a continuous valuation is closed: for `x ∈ U` the sections `a ∈ 𝒪_X(U)` with
`|a(x)| = 0` form a closed set, since by the ultrametric inequality a section with `|a(x)| ≠ 0`
keeps its absolute value under perturbations of smaller absolute value. -/
theorem ValuedRingedSpace.isClosed_support (X : ValuedRingedSpace.{u}) (x : X.carrier)
    (U : Opens X.carrier) (hx : x ∈ U) :
    IsClosed {a : X.presheaf.obj (op U) | (X.valuation x).vle
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) U x hx a) 0} := by
  let g : ↑(X.presheaf.obj (op U)) →+* _ :=
    (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) U x hx).hom
  let _ := X.valuation x
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  have hlt := (X.isOpen_vlt x U hx a).preimage (continuous_sub_right a)
  have hmem : a ∈ (fun c => c - a) ⁻¹' {c | ¬ g a ≤ᵥ g c} := by
    change ¬ g a ≤ᵥ g (a - a)
    rw [sub_self, map_zero]
    exact ha
  refine Filter.mem_of_superset (hlt.mem_nhds hmem) fun c hc hc0 => hc ?_
  change g c ≤ᵥ 0 at hc0
  have hneg : -g (c - a) ≤ᵥ g (c - a) := by
    rcases ValuativeRel.vle_total (-g (c - a)) (g (c - a)) with h | h
    · exact h
    · simpa using ValuativeRel.mul_vle_mul_left h (-1)
  have h := ValuativeRel.vle_add (hc0.trans (ValuativeRel.zero_vle _)) hneg
  change g a ≤ᵥ g (c - a)
  have e : g c + -g (c - a) = g a := by rw [map_sub]; ring
  rwa [e] at h

/-- Characterisation: a morphism of `(V)` preserves supports: `|f^♯a(x)| = 0 ↔ |a(f x)| = 0`. -/
theorem ValuedRingedSpace.Hom.vle_zero_iff {X Y : ValuedRingedSpace.{u}}
    (f : ValuedRingedSpace.Hom X Y) (x : X.carrier) (V : Opens Y.carrier)
    (hx : f.hom.base x ∈ V) (a : Y.presheaf.obj (op V)) :
    (X.valuation x).vle
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx (f.hom.c.app (op V) a)) 0 ↔
    (Y.valuation (f.hom.base x)).vle
      (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx a) 0 := by
  have h0 : f.hom.c.app (op V) 0 = 0 := (f.hom.c.app (op V)).1.map_zero
  have hX : TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx
      (0 : X.presheaf.obj (op ((Opens.map f.hom.base).obj V))) = 0 :=
    (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx).hom.map_zero
  have hY : TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx
      (0 : Y.presheaf.obj (op V)) = 0 :=
    (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx).hom.map_zero
  have h := f.vle_germ_iff x V hx a 0
  rw [h0, hX, hY] at h
  exact h

/-- A morphism of `(V)` preserves the sections of absolute value at least `1`:
`1 ≤ |f^♯a(x)| ↔ 1 ≤ |a(f x)|`. -/
theorem ValuedRingedSpace.Hom.one_vle_iff {X Y : ValuedRingedSpace.{u}}
    (f : ValuedRingedSpace.Hom X Y) (x : X.carrier) (V : Opens Y.carrier)
    (hx : f.hom.base x ∈ V) (a : Y.presheaf.obj (op V)) :
    (X.valuation x).vle 1
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx (f.hom.c.app (op V) a)) ↔
    (Y.valuation (f.hom.base x)).vle 1
      (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx a) := by
  have h1 : f.hom.c.app (op V) 1 = 1 := (f.hom.c.app (op V)).1.map_one
  have hX : TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx
      (1 : X.presheaf.obj (op ((Opens.map f.hom.base).obj V))) = 1 :=
    (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx).hom.map_one
  have hY : TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx
      (1 : Y.presheaf.obj (op V)) = 1 :=
    (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx).hom.map_one
  have h := f.vle_germ_iff x V hx 1 a
  rw [h1, hX, hY] at h
  exact h

namespace ValuedPoint

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Restriction of `R`-valued functions from `U` to `V ⊆ U`. -/
def restrictHom (R : TopCommRingCat.{u}) (X : TopCat.{u}) {U V : Opens X} (h : V ≤ U) :
    TopCommRingCat.of (U → R) ⟶ TopCommRingCat.of (V → R) :=
  ⟨RingHom.pi fun y => Pi.evalRingHom (fun _ : U => R) ⟨y.1, h y.2⟩,
    continuous_pi fun _ => continuous_apply _⟩

/-- The presheaf `U ↦ (U → R)` of `R`-valued functions, with the product topology. -/
def fnPresheaf (R : TopCommRingCat.{u}) (X : TopCat.{u}) :
    TopCat.Presheaf TopCommRingCat.{u} X where
  obj U := TopCommRingCat.of (U.unop → R)
  map i := restrictHom R X i.unop.le
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation `(U → R) → R` at a point `x ∈ U`. -/
def evalHom (R : TopCommRingCat.{u}) (X : TopCat.{u}) {U : Opens X} {x : X} (hx : x ∈ U) :
    (fnPresheaf R X).obj (op U) ⟶ R :=
  ⟨Pi.evalRingHom (fun _ : U => R) ⟨x, hx⟩, continuous_apply _⟩

/-- The cocone of evaluations at `x` over the neighbourhoods of `x`. -/
def evalCocone (R : TopCommRingCat.{u}) (X : TopCat.{u}) (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ fnPresheaf R X ⋙ forget₂ TopCommRingCat CommRingCat) where
  pt := CommRingCat.of R
  ι :=
    { app := fun U => CommRingCat.ofHom (evalHom R X U.unop.2).1
      naturality := fun _ _ _ => rfl }

/-- Evaluation at `x` on the stalk at `x`. -/
def stalkEval (R : TopCommRingCat.{u}) (X : TopCat.{u}) (x : X) :
    TopCat.Presheaf.stalk (C := CommRingCat) (fnPresheaf R X ⋙ forget₂ TopCommRingCat CommRingCat)
      x ⟶ CommRingCat.of R :=
  colimit.desc _ (evalCocone R X x)

theorem stalkEval_germ (R : TopCommRingCat.{u}) (X : TopCat.{u}) {U : Opens X} {x : X}
    (hx : x ∈ U) (f : (fnPresheaf R X ⋙ forget₂ TopCommRingCat CommRingCat).obj (op U)) :
    stalkEval R X x (TopCat.Presheaf.germ (fnPresheaf R X ⋙ forget₂ _ CommRingCat) U x hx f) =
      (f : U → R) ⟨x, hx⟩ :=
  congrArg (fun g : (fnPresheaf R X ⋙ forget₂ TopCommRingCat CommRingCat).obj (op U) ⟶
      CommRingCat.of R => g.hom f) (colimit.ι_desc (evalCocone R X x) (op ⟨U, hx⟩))

/-- `(U → R)` over the empty open is terminal. -/
def fnPresheafBotIsTerminal (R : TopCommRingCat.{u}) (X : TopCat.{u}) :
    IsTerminal ((fnPresheaf R X).obj (op ⊥)) := by
  haveI : IsEmpty (⊥ : Opens X) := ⟨fun ⟨_, hy⟩ => hy⟩
  exact IsTerminal.ofUniqueHom
    (fun _ => ⟨RingHom.pi fun y => isEmptyElim y, continuous_pi fun y => isEmptyElim y⟩)
    (fun _ _ => Subtype.ext (RingHom.ext fun _ => funext fun y => isEmptyElim y))

/-- The point. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit.{u + 1}

theorem fnPresheaf_isSheaf (R : TopCommRingCat.{u}) : (fnPresheaf R pt).IsSheaf :=
  TopCat.Presheaf.isSheaf_on_punit_of_isTerminal _ (fnPresheafBotIsTerminal R pt)

/-- The map of sheaves `(U → R) → (U → S)`, `g ↦ f ∘ g`, induced by `f : R → S`. -/
def pointHom {R S : TopCommRingCat.{u}} (f : R ⟶ S) :
    (fnPresheaf R pt) ⟶ (fnPresheaf S pt) where
  app U := ⟨RingHom.pi fun y => f.1.comp (Pi.evalRingHom (fun _ : U.unop => R) y),
    continuous_pi fun y => f.2.comp (continuous_apply y)⟩
  naturality _ _ _ := rfl

theorem isContinuous_comap {R S : TopCommRingCat.{u}} (v : Valuation S Γ) (hv : v.IsContinuous)
    (f : R ⟶ S) : (v.comap f.1).IsContinuous := fun b => (hv (f.1 b)).preimage f.2

end ValuedPoint

open ValuedPoint

namespace ValuedRingedSpace

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The valued point `(pt, R, v)`: the point with `𝒪 = R` and the valuation `v` on the
stalk `R`. -/
def valuedPoint (R : TopCommRingCat.{u}) (v : Valuation R Γ) (hv : v.IsContinuous) :
    ValuedRingedSpace.{u} where
  carrier := pt
  presheaf := fnPresheaf R pt
  IsSheaf := fnPresheaf_isSheaf R
  valuation x := ValuativeRel.ofValuation (v.comap (stalkEval R pt x).hom)
  isOpen_vlt x U hx b := by
    have h : IsOpen ((fun g : (fnPresheaf R pt).obj (op U) => (g : U → R) ⟨x, hx⟩) ⁻¹'
        {c | v c < v (b ⟨x, hx⟩)}) :=
      (hv _).preimage (continuous_apply (A := fun _ : U => R) _)
    convert h using 1
    ext a
    change ¬ v (stalkEval R pt x _) ≤ v (stalkEval R pt x _) ↔ _
    erw [stalkEval_germ, stalkEval_germ]
    exact not_le

/-- A morphism of `(V)` between valued points from a map of rings matching the valuations. -/
def valuedPointHom {R S : TopCommRingCat.{u}} (f : R ⟶ S) (v : Valuation S Γ)
    (hv : v.IsContinuous) :
    ValuedRingedSpace.Hom (valuedPoint S v hv)
      (valuedPoint R (v.comap f.1) (isContinuous_comap v hv f)) where
  hom := { base := 𝟙 pt, c := pointHom f }
  vle_germ_iff x V hx a b := by
    change v (stalkEval S pt x _) ≤ v (stalkEval S pt x _) ↔
      v (f.1 (stalkEval R pt x _)) ≤ v (f.1 (stalkEval R pt x _))
    erw [stalkEval_germ, stalkEval_germ, stalkEval_germ, stalkEval_germ]
    rfl

/-- Non-degenerate case: the valued point `(pt, R, v)` is an object of `(V)` whose valuation at the
point pulls back along the germ map `𝒪(U) = (U → R) → 𝒪_{pt} ≅ R` to `v`:
`|a(x)| ≤ |b(x)| ↔ v (a x) ≤ v (b x)`. -/
theorem valuedPoint_vle_germ_iff (R : TopCommRingCat.{u}) (v : Valuation R Γ)
    (hv : v.IsContinuous) (x : pt.{u}) (U : Opens pt.{u}) (hx : x ∈ U)
    (a b : (fnPresheaf R pt).obj (op U)) :
    ((valuedPoint R v hv).valuation x).vle
        (TopCat.Presheaf.germ ((valuedPoint R v hv).presheaf ⋙ forget₂ _ CommRingCat) U x hx a)
        (TopCat.Presheaf.germ ((valuedPoint R v hv).presheaf ⋙ forget₂ _ CommRingCat) U x hx b) ↔
      v ((a : U → R) ⟨x, hx⟩) ≤ v ((b : U → R) ⟨x, hx⟩) := by
  change v (stalkEval R pt x _) ≤ v (stalkEval R pt x _) ↔ _
  erw [stalkEval_germ, stalkEval_germ]

/-- Degenerate case: every stalk of an object of `(V)` is a nonzero ring, since a valuation on it
forces `1 ≠ 0`. -/
theorem nontrivial_stalk (X : ValuedRingedSpace.{u}) (x : X.carrier) :
    Nontrivial (TopCat.Presheaf.stalk (C := CommRingCat)
      (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) x) := by
  let _ := X.valuation x
  exact ⟨0, 1, fun h => ValuativeRel.not_vle_one_zero (by rw [← h])⟩

end ValuedRingedSpace
section OverField

universe v

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

/-- A map into the sections over a union is continuous when its restrictions to the pieces are. -/
theorem ValuedSpaceOver.continuous_of_forall_map (X : ValuedSpaceOver.{u, v} k) {E : Type*}
    [TopologicalSpace E] {ι : Type u} (V : ι → Opens X.carrier) {U : Opens X.carrier}
    (hU : (⨆ i, V i) = U) (t : E → X.presheaf.obj (op U))
    (h : ∀ i, Continuous fun e => X.presheaf.map (homOfLE (hU ▸ le_iSup V i)).op (t e)) :
    Continuous t := by
  subst hU
  change @Continuous _ _ _ (X.topology (⨆ i, V i)) t
  rw [X.topology_iSup V, continuous_iInf_rng]
  exact fun i => continuous_induced_rng.2 (h i)

/-- The structure sheaf of an object of `(V)` over `k` is a sheaf of topological rings. -/
theorem ValuedSpaceOver.isSheaf_topPresheaf (X : ValuedSpaceOver.{u, v} k) :
    X.topPresheaf.IsSheaf := by
  intro E U S hS x hx
  have hc := X.IsSheaf (CommRingCat.of E) S hS
  let y : Presieve.FamilyOfElements (X.presheaf ⋙ coyoneda.obj (op (CommRingCat.of E))) S.arrows :=
    fun V f hf => CommRingCat.ofHom (x f hf).1
  have hy : y.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h => CommRingCat.hom_ext
    (congrArg Subtype.val (hx g₁ g₂ h₁ h₂ h))
  obtain ⟨t, ht, huniq⟩ := hc y hy
  refine ⟨⟨t.hom, ?_⟩, fun V f hf => ?_, fun t' ht' => ?_⟩
  · let W : {V : Opens X.carrier // ∃ f : V ⟶ U, S f} → Opens X.carrier := fun V => V.1
    have hW : (⨆ i, W i) = U := le_antisymm (iSup_le fun i => i.2.choose.le) fun z hz => by
      obtain ⟨V, f, hf, hzV⟩ := hS z hz
      exact Opens.mem_iSup.2 ⟨⟨V, f, hf⟩, hzV⟩
    refine X.continuous_of_forall_map W hW t.hom fun i => ?_
    obtain ⟨V, f, hf⟩ := i
    exact (x f hf).2.congr fun e => (congrFun (congrArg
      (fun g : CommRingCat.of E ⟶ X.presheaf.obj (op V) => (g.hom : E → _)) (ht f hf)) e).symm
  · exact Subtype.ext (congrArg CommRingCat.Hom.hom (ht f hf))
  · exact Subtype.ext (congrArg CommRingCat.Hom.hom
      (huniq (CommRingCat.ofHom t'.1) fun V f hf => CommRingCat.hom_ext
        (congrArg Subtype.val (ht' f hf))))

/-- Link: an object of the category `(V)` over `k`, with the maps from `k` and the locality of
its stalks forgotten and each valuation replaced by its relation, is an object of `(V)`. -/
def ValuedSpaceOver.toValuedRingedSpace (X : ValuedSpaceOver.{u, v} k) :
    ValuedRingedSpace.{u} where
  carrier := X.carrier
  presheaf := X.topPresheaf
  IsSheaf := X.isSheaf_topPresheaf
  valuation x := ValuativeRel.ofValuation (X.valuation x)
  isOpen_vlt x U hx b := by
    change IsOpen {a : X.presheaf.obj (op U) |
      ¬ X.valuation x (X.presheaf.germ U x hx b) ≤ X.valuation x (X.presheaf.germ U x hx a)}
    rcases eq_or_ne (X.valuation x (X.presheaf.germ U x hx b)) 0 with h0 | h0
    · convert isOpen_empty using 1
      refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ha ?_
      rw [h0]
      exact zero_le
    · have heq : {a : X.presheaf.obj (op U) |
          ¬ X.valuation x (X.presheaf.germ U x hx b) ≤ X.valuation x (X.presheaf.germ U x hx a)} =
          {a | X.valuation x (X.presheaf.germ U x hx a) < Units.mk0 _ h0} :=
        Set.ext fun _ => not_le
      exact heq ▸ X.isOpen_valuation_lt x U hx (Units.mk0 _ h0)

/-- Link: a morphism of `(V)` over `k` is a morphism of `(V)`. -/
theorem ValuedSpaceOver.exists_hom_toValuedRingedSpace {X Y : ValuedSpaceOver.{u, v} k}
    (f : X ⟶ Y) :
    ∃ g : ValuedRingedSpace.Hom X.toValuedRingedSpace Y.toValuedRingedSpace,
      g.hom.base = f.1.base := by
  refine ⟨⟨{
    base := f.1.base
    c :=
      { app := fun V => ⟨(f.1.c.app V).hom, f.2.1 V.unop⟩
        naturality := fun _ _ i =>
          Subtype.ext (congrArg CommRingCat.Hom.hom (f.1.c.naturality i)) } }, ?_⟩, rfl⟩
  intro (x : X.carrier) V hx a b
  have h := f.2.2.2 x (Y.presheaf.germ V (f.1.base x) hx a) (Y.presheaf.germ V (f.1.base x) hx b)
  change X.valuation x (f.1.stalkMap x _) ≤ X.valuation x (f.1.stalkMap x _) ↔ _ at h
  erw [LocallyRingedSpace.stalkMap_germ_apply f.1 V x hx a,
    LocallyRingedSpace.stalkMap_germ_apply f.1 V x hx b] at h
  exact h

end OverField

section Examples

open ValuedPoint ValuedRingedSpace

/-- `ℚ₂` as a topological ring. -/
abbrev rationals₂ : TopCommRingCat.{0} := TopCommRingCat.of ℚ_[2]

/-- The `2`-adic valuation `|a|₂ = ‖a‖₊` on `ℚ₂`. -/
abbrev valuation₂ : Valuation rationals₂ NNReal := NormedField.valuation

theorem valuation₂_isContinuous : valuation₂.IsContinuous := fun _ =>
  isOpen_lt continuous_nnnorm continuous_const

/-- The point `Spa(ℚ₂, ℤ₂) = (pt, ℚ₂, |·|₂)` is an object of `(V)`: its valuation at the point
compares two sections by their `2`-adic absolute values. -/
theorem valuedPoint_padic_vle_iff (x : pt.{0}) (a b : (fnPresheaf rationals₂ pt).obj (op ⊤)) :
    ((valuedPoint rationals₂ valuation₂ valuation₂_isContinuous).valuation x).vle
        (TopCat.Presheaf.germ ((valuedPoint rationals₂ valuation₂ valuation₂_isContinuous).presheaf ⋙
          forget₂ _ CommRingCat) ⊤ x trivial a)
        (TopCat.Presheaf.germ ((valuedPoint rationals₂ valuation₂ valuation₂_isContinuous).presheaf ⋙
          forget₂ _ CommRingCat) ⊤ x trivial b) ↔
      ‖(a : (⊤ : Opens pt.{0}) → ℚ_[2]) ⟨x, trivial⟩‖ ≤
        ‖(b : (⊤ : Opens pt.{0}) → ℚ_[2]) ⟨x, trivial⟩‖ :=
  (valuedPoint_vle_germ_iff rationals₂ valuation₂ valuation₂_isContinuous x ⊤ trivial a b).trans
    Iff.rfl

/-- All morphisms between values of the sheaf of `ℚ₂`-valued functions on a point are equal: a
continuous ring endomorphism of `ℚ₂` is the identity. -/
theorem fnPresheaf_padic_hom_eq (U V : (Opens pt.{0})ᵒᵖ)
    (g h : (fnPresheaf rationals₂ pt).obj U ⟶ (fnPresheaf rationals₂ pt).obj V) : g = h := by
  have key : ∀ (g : (fnPresheaf rationals₂ pt).obj U ⟶ (fnPresheaf rationals₂ pt).obj V)
      (c : ℚ_[2]) (v : ↥(unop V)), g.1 (fun _ => c) v = c := by
    intro g c v
    let φ : ℚ_[2] →+* ℚ_[2] :=
      (Pi.evalRingHom (fun _ : ↥(unop V) => ℚ_[2]) v).comp (g.1.comp (Pi.constRingHom _ _))
    have hφ : Continuous φ :=
      (continuous_apply v).comp (g.2.comp (continuous_pi fun _ => continuous_id))
    have h : (φ : ℚ_[2] → ℚ_[2]) = id := by
      refine (Padic.denseRange_ratCast 2).equalizer hφ continuous_id ?_
      funext q
      exact map_ratCast φ q
    exact congrFun h c
  apply Subtype.ext
  apply RingHom.ext
  intro s
  funext v
  have hs : ∃ c : ℚ_[2], s = fun _ => c := by
    by_cases hU : PUnit.unit ∈ unop U
    · exact ⟨s ⟨PUnit.unit, hU⟩, funext fun _ => rfl⟩
    · exact ⟨0, funext fun u => absurd u.2 hU⟩
  obtain ⟨c, rfl⟩ := hs
  rw [key g c v, key h c v]

/-- The only endomorphism of the point `Spa(ℚ₂, ℤ₂)` in `(V)` is the identity. -/
theorem valuedPoint_padic_end_eq
    (f : valuedPoint rationals₂ valuation₂ valuation₂_isContinuous ⟶
      valuedPoint rationals₂ valuation₂ valuation₂_isContinuous) : f = 𝟙 _ := by
  apply ValuedRingedSpace.Hom.ext
  refine PresheafedSpace.ext _ _ ?_ ?_
  · ext x
    rfl
  · exact NatTrans.ext (funext fun U => fnPresheaf_padic_hom_eq _ _ _ _)

/-- `ℤ` as a discrete topological ring. -/
abbrev intRing : TopCommRingCat.{0} := TopCommRingCat.of ℤ

/-- The trivial valuation of `ℤ`. -/
abbrev trivialValuation : Valuation intRing NNReal :=
  haveI : DecidablePred fun a : ℤ => a = 0 := fun a => decEq a 0
  (1 : Valuation ℤ NNReal)

/-- The `2`-adic valuation of `ℤ`. -/
abbrev valuationInt₂ : Valuation intRing NNReal :=
  valuation₂.comap (Int.castRingHom ℚ_[2])

/-- The valuations matter: the identity of the topologically ringed space `(pt, ℤ)` is not a
morphism of `(V)` from the point with the trivial valuation to the point with the `2`-adic one,
as `1 ≤ |2|` holds at the first and fails at the second. -/
theorem not_hom_trivial_to_padic
    (f : ValuedRingedSpace.Hom
      (valuedPoint intRing trivialValuation fun _ => isOpen_discrete _)
      (valuedPoint intRing valuationInt₂ fun _ => isOpen_discrete _)) :
    f.hom ≠ { base := 𝟙 pt, c := pointHom (𝟙 intRing) } := by
  intro hf
  have h := f.vle_germ_iff PUnit.unit ⊤ trivial (fun _ => 1) (fun _ => 2)
  obtain ⟨hom, _⟩ := f
  subst hf
  have h1 := (valuedPoint_vle_germ_iff intRing trivialValuation (fun _ => isOpen_discrete _)
    PUnit.unit ⊤ trivial (fun _ => 1) (fun _ => 2)).2
    (by show trivialValuation 1 ≤ trivialValuation 2; rw [map_one, trivialValuation, Valuation.one_apply_of_ne_zero (by decide)])
  have h2 := (valuedPoint_vle_germ_iff intRing valuationInt₂ (fun _ => isOpen_discrete _)
    PUnit.unit ⊤ trivial (fun _ => 1) (fun _ => 2)).1 (h.1 h1)
  change ‖((1 : ℤ) : ℚ_[2])‖₊ ≤ ‖((2 : ℤ) : ℚ_[2])‖₊ at h2
  rw [Int.cast_one, nnnorm_one, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm] at h2
  have h3 := Padic.norm_p (p := 2)
  push_cast at h2 h3
  rw [h3] at h2
  norm_num at h2

end Examples

end AlgebraicGeometry

end
