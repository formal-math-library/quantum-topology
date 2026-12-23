/-
Families of structured surfaces as simplices of planar bordisms, and their stabilisations.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.FusionFieldTheory.Closed.FamilyBordism
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation

/-!
# Families of structured surfaces

A smooth family of embeddings of a closed surface between the intervals of the two directions,
with continuous linear maps to the fibres that are injective on the tangent planes, is a simplex
of bordisms of dimension two.  Its vertices are the members of the family, and its stabilisation
is the product of the family with the unit interval.

## Main definitions and results

* `FusionFieldTheory.Stabilise.surfaceGraph H g A`: the graph of the family.
* `FusionFieldTheory.Stabilise.exists_surfaceFamily`: the simplex.
* `FusionFieldTheory.Stabilise.preimage_surfaceGraph`: its faces.
* `FusionFieldTheory.Stabilise.stabiliseGraph_surfaceGraph`: its stabilisation.
-/

open Bundle Module Set Function Topology Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Stabilise

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  {r l : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The graph of a family of structured surfaces: at every time and point a tangent vector of the
member goes to its value. -/
def surfaceGraph (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)) (g : (Fin l → ℝ) × S → X)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 2)) E 2 l) :=
  range fun z : ((Fin l → ℝ) × S) × EuclideanSpace ℝ (Fin 2) =>
    (((familyPoint H z.1).toInf, extendZeroProd r 2
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H z.1.1) z.1.2 z.2)),
      (⟨g z.1, A z.1 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H z.1.1) z.1.2 z.2)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E))

variable {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}

omit [TopologicalSpace X] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- The points of a family of structured surfaces are those of the family. -/
theorem support_surfaceGraph (g : (Fin l → ℝ) × S → X)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q)) :
    GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (surfaceGraph H g A) =
      range fun q => (familyPoint H q).toInf := by
  refine Set.Subset.antisymm ?_ (range_subset_iff.2 fun q => ⟨_, ⟨(q, 0), rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨z.1, rfl⟩

omit [TopologicalSpace X] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- The graph of a family restricted to a vertex is that of the member of the family there. -/
theorem preimage_surfaceGraph (g : (Fin l → ℝ) × S → X)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q)) (f : Fin 1 → Fin (l + 1))
    (a : Fin l → ℝ) (hf : ExtSimplex.map f (timePoint 0) = timePoint a) :
    GraphInf.map f ⁻¹' surfaceGraph H g A =
      surfaceGraph (l := 0) (fun _ => H a) (fun q => g (a, q.2)) (fun q => A (a, q.2)) := by
  have hv : ∀ s : ExtSimplex 0, s = timePoint (0 : Fin 0 → ℝ) := fun s =>
    (timePoint_tail s).symm.trans (congrArg timePoint (Subsingleton.elim _ _))
  ext z
  constructor
  · rintro ⟨⟨⟨b, x⟩, u⟩, h⟩
    have ht : timePoint b = timePoint a := (congrArg (fun w => w.1.1.2.2) h).trans
      ((congrArg (ExtSimplex.map f) (hv z.1.1.2.2)).trans hf)
    obtain rfl : b = a :=
      funext fun i => by simpa [timePoint] using congrFun (congrArg Subtype.val ht) i.succ
    refine ⟨(((0 : Fin 0 → ℝ), x), u), ?_⟩
    have e1 := congrArg (fun w => w.1.1.1) h
    have e2 := congrArg (fun w => w.1.1.2.1) h
    have e3 := congrArg (fun w => w.1.2) h
    have e4 := congrArg Prod.snd h
    exact Prod.ext (Prod.ext (Prod.ext e1 (Prod.ext e2 (hv _).symm)) e3) e4
  · rintro ⟨⟨⟨t, x⟩, u⟩, rfl⟩
    obtain rfl : t = 0 := Subsingleton.elim _ _
    exact ⟨((a, x), u), Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hf.symm)) rfl) rfl⟩

omit [TopologicalSpace X] [TopologicalSpace X'] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- **The stabilisation of a family of structured surfaces** is the product of the family with the
unit interval, structured by `Φ` after the linear maps. -/
theorem stabiliseGraph_surfaceGraph
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) (hI : I 2 = IntSimplex.unit _ l)
    {g : (Fin l → ℝ) × S → X} (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q))
    {g' : (Fin l → ℝ) × S → X'}
    (A' : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' q))
    (hval : ∀ q v c, (⟨g' q, A' q (v, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      Φ (⟨g q, A q v⟩, c)) :
    stabiliseGraph Φ (surfaceGraph H g A) =
      productGraph H I (fun q => g' (q.1, q.2.1)) (fun q => A' (q.1, q.2.1)) := by
  have hsnoc : ∀ (w : Fin 2 → ℝ) (c : ℝ), Fin.snoc (α := fun _ => ℝ) w c = ![w 0, w 1, c] :=
    fun w c => funext fun i => by fin_cases i <;> rfl
  have hpt : ∀ q : (Fin l → ℝ) × S × ℝ, (productPoint H q).toInf =
      ((extendZero r (H q.1 q.2.1).1, Fin.snoc (α := fun _ => ℝ) (H q.1 q.2.1).2 q.2.2,
        timePoint q.1) : TotalInf 3 l) := fun q =>
    Prod.ext rfl (Prod.ext ((withHeight_snd (H q.1 q.2.1) q.2.2).trans (hsnoc _ _).symm) rfl)
  have hvec : ∀ (w : (Fin r → ℝ) × (Fin 2 → ℝ)) (c : ℝ), extendZeroProd r 3 (withHeight r (w, c)) =
      ((extendZero r w.1, Fin.snoc (α := fun _ => ℝ) w.2 c) : (ℕ → ℝ) × (Fin 3 → ℝ)) :=
    fun w c => Prod.ext rfl ((withHeight_snd w c).trans (hsnoc _ _).symm)
  have hdom : ∀ q : (Fin l → ℝ) × S × ℝ, q ∈ productDomain I ↔ q.2.2 ∈ Ioo (0 : ℝ) 1 := fun q => by
    simp [productDomain, hI, IntSimplex.unit]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨q, v⟩, rfl⟩, h, hh, c, rfl⟩
    exact ⟨(q.1, q.2, h), (hdom _).2 hh, v, c,
      Prod.ext (Prod.ext (hpt (q.1, q.2, h)) (hvec _ c)) (hval q _ c)⟩
  · rintro ⟨q, hq, v, c, rfl⟩
    exact ⟨_, ⟨((q.1, q.2.1), v), rfl⟩, q.2.2, (hdom q).1 hq, c,
      Prod.ext (Prod.ext (hpt q) (hvec _ c)) (hval _ _ c)⟩

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S]

/-- **A family of structured surfaces is a simplex** of bordisms of dimension two, between the
intervals of both directions. -/
theorem exists_surfaceFamily
    (hH : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
      (fun q : (Fin l → ℝ) × S => H q.1 q.2))
    (hinj : ∀ t, Injective (H t))
    (hd : ∀ t x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × S => (H q.1 q.2).1))
    {k : Fin 2 → ℕ} (hk : k = fun _ => 1) (I : ∀ i, IntSimplex (k i) l)
    (hbtw : ∀ t x i, (I i).b 0 (timePoint t) < (H t x).2 i ∧
      (H t x).2 i < (I i).a (Fin.last _) (timePoint t))
    {g : (Fin l → ℝ) × S → X} (hg : Continuous g)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q))
    (hA : Continuous fun z : ((Fin l → ℝ) × S) × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
    (hker : ∀ q v, A q (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2 v) = 0 →
      v = 0) :
    ∃ σ : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l,
      σ.1.1 = I ∧ σ.1.2 0 = surfaceGraph H g A := by
  subst hk
  have hbox : ∀ q, (familyPoint H q).2 ∈ boxFamily I := fun q i =>
    ⟨((I i).lt 0 _).trans (hbtw q.1 q.2 i).1, (hbtw q.1 q.2 i).2.trans ((I i).lt (Fin.last _) _)⟩
  obtain ⟨τ, hτI, hτM, hemb, hvert⟩ := exists_pBordSimplex_familyPoint I H hH hinj hd hbdd
    (fun q hq => absurd hq ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint))
    fun t x _ i j h1 h2 => by
      exfalso
      fin_cases j
      · exact not_le.2 (hbtw t x i).1 h2
      · exact not_le.2 (hbtw t x i).2 h1
  have hM : τ.M = range (familyPoint H) := by
    rw [hτM, eq_univ_of_forall (s := {q | (familyPoint H q).2 ∈ boxFamily I}) hbox, image_univ]
  let ψ : (Fin l → ℝ) × S ≃ₜ τ.M := hemb.toHomeomorph.trans (Homeomorph.setCongr hM.symm)
  have hψ : ∀ y : τ.M, familyPoint H (ψ.symm y) = y := fun y =>
    congrArg Subtype.val (ψ.apply_symm_apply y)
  have hv : ∀ (y : τ.M) (w : (Fin r → ℝ) × (Fin 2 → ℝ)), w ∈ verticalSpace τ.M y ↔
      ∃ v, mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H (ψ.symm y).1) (ψ.symm y).2 v = w := by
    intro y w
    rw [← hψ y, hvert _ (hbox _)]
    rfl
  let triv₀ : ∀ y : τ.M, verticalSpace τ.M y →ₗ[ℝ] E (g (ψ.symm y)) := fun y =>
    (A (ψ.symm y)).comp (Submodule.subtype _)
  have hinj₀ : ∀ y, Injective (triv₀ y) := fun y => by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, hvw⟩ := (hv y w).1 w.2
    have hv0 : v = 0 := hker _ v ((congrArg (A (ψ.symm y)) hvw).trans hw)
    exact Subtype.ext (hvw.symm.trans (hv0 ▸ map_zero _))
  have hfin : ∀ x, finrank ℝ (E x) = 2 := fun x =>
    ((trivializationAt (EuclideanSpace ℝ (Fin 2)) E x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ x)).finrank_eq.trans finrank_euclideanSpace_fin
  let triv : ∀ y : τ.M, verticalSpace τ.M y ≃ₗ[ℝ] E (g (ψ.symm y)) := fun y =>
    have : FiniteDimensional ℝ (E (g (ψ.symm y))) :=
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    LinearEquiv.ofInjectiveOfFinrankEq (triv₀ y) (hinj₀ y)
      ((τ.finrank_verticalSpace y.2).trans (hfin _).symm)
  have hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g (ψ.symm ⟨q.1.1, q.2.1⟩))
        (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :=
    hA.comp ((ψ.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  let σ : StrSimplex (EuclideanSpace ℝ (Fin 2)) E r 2 2 (fun _ => 1) l :=
    StrSimplex.ofContinuous τ (fun y => g (ψ.symm y)) (hg.comp ψ.symm.continuous) triv hcont
  refine ⟨⟨(I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, hτI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨⟨p, w⟩, hp, hw⟩, rfl⟩
    obtain ⟨v, hvw⟩ := (hv ⟨p, hp⟩ w).1 hw
    refine ⟨(ψ.symm ⟨p, hp⟩, v), Prod.ext (Prod.ext (congrArg Total.toInf (hψ ⟨p, hp⟩))
      (congrArg (extendZeroProd r 2) hvw)) ?_⟩
    change (⟨g _, A _ _⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
      ⟨g (ψ.symm ⟨p, hp⟩), A (ψ.symm ⟨p, hp⟩) w⟩
    exact congrArg (fun u => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g (ψ.symm ⟨p, hp⟩))
      (A (ψ.symm ⟨p, hp⟩) u)) hvw
  · rintro ⟨⟨q, v⟩, rfl⟩
    have hq : ψ.symm (ψ q) = q := ψ.symm_apply_apply q
    have hw : mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2 v ∈
        verticalSpace τ.M (ψ q : Total r 2 l) := (hv _ _).2 (by rw [hq]; exact ⟨v, rfl⟩)
    refine ⟨⟨((ψ q : Total r 2 l), _), (ψ q).2, hw⟩, Prod.ext rfl ?_⟩
    change (⟨g (ψ.symm (ψ q)), A (ψ.symm (ψ q)) _⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = _
    rw [hq]
    rfl

end FusionFieldTheory.Stabilise
