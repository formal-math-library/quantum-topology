/-
The cohomology of a product with a vector space relative to the non-zero vectors.
-/
import Canon.Lemmas.RelativeCohomology.DegreeZero
import Canon.Lemmas.RelativeCohomology.EuclideanFree

/-!
# Products with a vector space, relative to the non-zero vectors

For a space `X` and a real vector space `V` of dimension `k` the cohomology of `X × V` relative
to the pairs with a vector other than zero vanishes in the degrees below `k`, and in degree `k` a
class is zero as soon as its restriction to every fibre `{x} × V` is zero.  Both follow by
induction on `k` from the cross product with the class of the line.

## Main definitions

* `ComparisonTheorems.FramingNumber.offZero X V`: the pairs with a vector other than zero.
* `ComparisonTheorems.FramingNumber.fibreMap V x`: the inclusion of the fibre over `x`.

## Main results

* `ComparisonTheorems.FramingNumber.subsingleton_offZero`: the vanishing below degree `k`.
* `ComparisonTheorems.FramingNumber.eq_zero_of_forall_fibreMap`: the detection on the fibres in
  degree `k`.
-/

open Set AlgebraicTopology AlgebraicTopology.relativeCohomology

namespace ComparisonTheorems.FramingNumber

/-- The pairs of a point of `X` and a vector of `V` other than zero. -/
def offZero (X V : Type) [Zero V] : Set (X × V) := Prod.snd ⁻¹' ({0}ᶜ : Set V)

/-- The inclusion of the fibre over `x` in a product. -/
def fibreMap {X : Type} [TopologicalSpace X] (V : Type) [TopologicalSpace V] (x : X) :
    C(V, X × V) :=
  ⟨fun v => (x, v), by fun_prop⟩

/-- Membership in `offZero`. -/
theorem mem_offZero_iff {X V : Type} [Zero V] {p : X × V} : p ∈ offZero X V ↔ p.2 ≠ 0 := Iff.rfl

/-- The inclusion of a fibre respects the vectors other than zero. -/
theorem mapsTo_fibreMap {X : Type} [TopologicalSpace X] (V : Type) [TopologicalSpace V] [Zero V]
    (x : X) : MapsTo (fibreMap V x) ({0}ᶜ : Set V) (offZero X V) :=
  fun v hv => mem_offZero_iff.2 (show v ≠ 0 from hv)

variable (R : Type) [CommRing R]

/-- A class of degree `0` of a pair is zero if every point is joined to a point of the
subspace. -/
theorem subsingleton_zero_of_joined {X : Type} [TopologicalSpace X] {S : Set X}
    (h : ∀ x, ∃ y ∈ S, Joined x y) : Subsingleton (relativeCohomology R X R S 0) := by
  refine subsingleton_of_forall_eq 0 fun c => eq_zero_of_forall_map_const_eq_zero R c fun x => ?_
  obtain ⟨y, hy, ⟨γ⟩⟩ := h x
  have key := map_eq_of_homotopy R R 0 (f := ContinuousMap.const Unit x)
    (g := ContinuousMap.const Unit y) (S := ∅) (T := S) (mapsTo_empty _ _) (mapsTo_empty _ _)
    ⟨fun p => γ p.1, by fun_prop⟩ (fun _ => γ.source) (fun _ => γ.target)
    fun _ _ hx => hx.elim
  refine (LinearMap.congr_fun key c).trans ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  have hφ : (φ : singularCochain X R 0) ∈ relativeCochains R X R S 0 := φ.2.1
  exact mem_relativeCoboundaries_zero_iff.2
    (singularCochainMap_eq_zero_of_mem_relativeCochains (ContinuousMap.const Unit y)
      (fun _ => hy) hφ)

section Split

variable (X : Type) [TopologicalSpace X] (k : ℕ)

/-- Splitting off the last coordinate of the vector. -/
def splitLast : C(X × (Fin (k + 1) → ℝ), (X × (Fin k → ℝ)) × ℝ) :=
  ⟨fun p => ((p.1, fun i => p.2 i.castSucc), p.2 (Fin.last k)), by fun_prop⟩

/-- Joining the last coordinate to the vector. -/
def joinLast : C((X × (Fin k → ℝ)) × ℝ, X × (Fin (k + 1) → ℝ)) :=
  ⟨fun p => (p.1.1, Fin.snoc p.1.2 p.2), (continuous_fst.comp continuous_fst).prodMk
    (continuous_pi fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact continuous_snd
      · simp only [Fin.snoc_castSucc]
        exact (continuous_apply j).comp (continuous_snd.comp continuous_fst))⟩

variable {X k}

/-- Splitting off the last coordinate keeps the vectors other than zero. -/
theorem mapsTo_splitLast : MapsTo (splitLast X k) (offZero X (Fin (k + 1) → ℝ))
    (Prod.fst ⁻¹' offZero X (Fin k → ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := by
  intro p hp
  by_contra h
  rw [mem_union, not_or] at h
  have h1 : (fun i : Fin k => p.2 i.castSucc) = 0 := not_not.1 h.1
  have h2 : p.2 (Fin.last k) = 0 := not_not.1 h.2
  exact hp (funext fun i => Fin.lastCases h2 (fun j => congrFun h1 j) i)

/-- Joining the last coordinate keeps the vectors other than zero. -/
theorem mapsTo_joinLast : MapsTo (joinLast X k)
    (Prod.fst ⁻¹' offZero X (Fin k → ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ))
    (offZero X (Fin (k + 1) → ℝ)) := by
  intro p hp h0
  have h0' : (Fin.snoc p.1.2 p.2 : Fin (k + 1) → ℝ) = 0 := h0
  rcases hp with hp | hp
  · exact hp (funext fun i => by simpa using congrFun h0' i.castSucc)
  · exact hp (by simpa using congrFun h0' (Fin.last k))

/-- Splitting off the last coordinate is a homeomorphism of pairs. -/
theorem bijective_map_splitLast (m : ℕ) :
    Function.Bijective (map R R m (splitLast X k) mapsTo_splitLast) := by
  refine bijective_map_of_inverse R R m _ (joinLast X k) _ mapsTo_joinLast
    (ContinuousMap.ext fun p => Prod.ext rfl (funext fun i => ?_))
    (ContinuousMap.ext fun p => Prod.ext (Prod.ext rfl (funext fun i => ?_)) ?_)
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [splitLast, joinLast]
  · simp [splitLast, joinLast]
  · simp [splitLast, joinLast]

/-- The pairs with a vector other than zero form an open set. -/
theorem isOpen_offZero (V : Type) [Zero V] [TopologicalSpace V] [T1Space V] :
    IsOpen (offZero X V) :=
  isOpen_compl_singleton.preimage continuous_snd

end Split

/-- **Vanishing below the dimension, in coordinates.** -/
theorem subsingleton_offZero_fin (k : ℕ) : ∀ (X : Type) [TopologicalSpace X] (m : ℕ), m < k →
    Subsingleton (relativeCohomology R (X × (Fin k → ℝ)) R (offZero X (Fin k → ℝ)) m) := by
  induction k with
  | zero => exact fun X _ m hm => absurd hm (by omega)
  | succ k ih =>
    intro X _ m hm
    suffices h : Subsingleton (relativeCohomology R ((X × (Fin k → ℝ)) × ℝ) R
        (Prod.fst ⁻¹' offZero X (Fin k → ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) m) from
      (bijective_map_splitLast R (X := X) (k := k) m).surjective.subsingleton
    cases m with
    | zero =>
      refine subsingleton_zero_of_joined R fun p => ⟨(p.1, 1), Or.inr one_ne_zero, ?_⟩
      exact ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + t), by fun_prop⟩, by simp, by simp⟩⟩
    | succ m =>
      have := ih X m (by omega)
      exact (bijective_crossProduct_stepClass R (X := X × (Fin k → ℝ))
        (isOpen_offZero (Fin k → ℝ)) m).surjective.subsingleton

/-- The cross product with the class of the line of a class, restricted to a fibre. -/
theorem map_fibreMap_splitLast {X : Type} [TopologicalSpace X] {k : ℕ} (x : X)
    (a : relativeCohomology R (X × (Fin k → ℝ)) R (offZero X (Fin k → ℝ)) k) :
    map R R (k + 1) (fibreMap (Fin (k + 1) → ℝ) x) (mapsTo_fibreMap _ x)
        (map R R (k + 1) (splitLast X k) mapsTo_splitLast
          (crossProduct R
            (isOpen_preimage_fst_of_isOpen (isOpen_offZero (Fin k → ℝ)) ({0}ᶜ : Set ℝ))
            (isOpen_preimage_snd_of_isOpen (offZero X (Fin k → ℝ)) (B := ({0}ᶜ : Set ℝ))
              isOpen_compl_singleton) a
            (stepClass R continuous_id id_ne_zero_of_mem_compl_zero))) =
      map R R (k + 1) (euclideanSplitLast k) (mapsTo_euclideanSplitLast k)
        (crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton ({0}ᶜ : Set ℝ))
          (isOpen_preimage_snd_of_isOpen ({0}ᶜ : Set (Fin k → ℝ)) (B := ({0}ᶜ : Set ℝ))
            isOpen_compl_singleton)
          (map R R k (fibreMap (Fin k → ℝ) x) (mapsTo_fibreMap _ x) a)
          (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)) := by
  have hid : map R R 1 (ContinuousMap.id ℝ) (mapsTo_id ({0}ᶜ : Set ℝ))
      (stepClass R continuous_id id_ne_zero_of_mem_compl_zero) =
        stepClass R continuous_id id_ne_zero_of_mem_compl_zero :=
    LinearMap.congr_fun (map_id R R ({0}ᶜ : Set ℝ) 1 (mapsTo_id _)) _
  have h := map_crossProduct R
    (isOpen_preimage_fst_of_isOpen (isOpen_offZero (X := X) (Fin k → ℝ)) ({0}ᶜ : Set ℝ))
    (isOpen_preimage_snd_of_isOpen (offZero X (Fin k → ℝ)) (B := ({0}ᶜ : Set ℝ))
      isOpen_compl_singleton)
    (isOpen_preimage_fst_of_isOpen (A := ({0}ᶜ : Set (Fin k → ℝ))) isOpen_compl_singleton
      ({0}ᶜ : Set ℝ))
    (isOpen_preimage_snd_of_isOpen ({0}ᶜ : Set (Fin k → ℝ)) (B := ({0}ᶜ : Set ℝ))
      isOpen_compl_singleton)
    (fibreMap (Fin k → ℝ) x) (ContinuousMap.id ℝ) (mapsTo_fibreMap _ x) (mapsTo_id _) a
    (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
  rw [hid] at h
  rw [← h]
  have h1 : MapsTo ((splitLast X k).comp (fibreMap (Fin (k + 1) → ℝ) x)) ({0}ᶜ : Set _)
      (Prod.fst ⁻¹' offZero X (Fin k → ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    mapsTo_splitLast.comp (mapsTo_fibreMap _ x)
  have h2 : MapsTo ((ContinuousMap.prodMap (fibreMap (Fin k → ℝ) x) (ContinuousMap.id ℝ)).comp
      (euclideanSplitLast k)) ({0}ᶜ : Set _)
      (Prod.fst ⁻¹' offZero X (Fin k → ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := h1
  rw [map_map R R (k + 1) (splitLast X k) (fibreMap (Fin (k + 1) → ℝ) x) mapsTo_splitLast
    (mapsTo_fibreMap _ x) _ h1]
  rw [map_map R R (k + 1) (ContinuousMap.prodMap (fibreMap (Fin k → ℝ) x) (ContinuousMap.id ℝ))
    (euclideanSplitLast k) _ (mapsTo_euclideanSplitLast k) _ h2]
  exact LinearMap.congr_fun (map_congr R R (k + 1) h1 h2 rfl) _

/-- **Detection on the fibres, in coordinates.** -/
theorem eq_zero_of_forall_fibreMap_fin (k : ℕ) : ∀ (X : Type) [TopologicalSpace X]
    (c : relativeCohomology R (X × (Fin k → ℝ)) R (offZero X (Fin k → ℝ)) k),
    (∀ x, map R R k (fibreMap (Fin k → ℝ) x) (mapsTo_fibreMap _ x) c = 0) → c = 0 := by
  induction k with
  | zero =>
    intro X _ c h
    refine eq_zero_of_forall_map_const_eq_zero R c fun p => ?_
    have h1 : MapsTo ((fibreMap (Fin 0 → ℝ) p.1).comp (ContinuousMap.const Unit p.2)) (∅ : Set Unit)
      (offZero X (Fin 0 → ℝ)) := mapsTo_empty _ _
    have e := map_map R R 0 (fibreMap (Fin 0 → ℝ) p.1) (ContinuousMap.const Unit p.2)
      (mapsTo_fibreMap _ p.1) (mapsTo_empty _ _) c h1
    rw [h p.1, map_zero] at e
    exact e.symm
  | succ k ih =>
    intro X _ c h
    obtain ⟨c', rfl⟩ := (bijective_map_splitLast R (k + 1)).2 c
    obtain ⟨a, rfl⟩ := (bijective_crossProduct_stepClass R (X := X × (Fin k → ℝ))
      (isOpen_offZero (Fin k → ℝ)) k).2 c'
    have ha : a = 0 := ih X a fun x => by
      refine (bijective_crossProduct_stepClass R (X := Fin k → ℝ)
        (S := ({0}ᶜ : Set (Fin k → ℝ))) isOpen_compl_singleton k).1 ?_
      refine (bijective_map_euclideanSplitLast R k (k + 1)).1 ?_
      refine (map_fibreMap_splitLast R x a).symm.trans ((h x).trans ?_)
      simp only [map_zero, LinearMap.zero_apply]
    simp only [ha, map_zero, LinearMap.zero_apply]

section VectorSpace

variable (X : Type) [TopologicalSpace X]

/-- A continuous map of the fibres, on a product. -/
def fibrewise {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] (f : C(V, V')) :
    C(X × V, X × V') :=
  ContinuousMap.prodMap (ContinuousMap.id X) f

/-- A map of the fibres that keeps the vectors other than zero keeps them on a product. -/
theorem mapsTo_fibrewise {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] [Zero V]
    [Zero V'] {f : C(V, V')} (hf : MapsTo f ({0}ᶜ : Set V) ({0}ᶜ : Set V')) :
    MapsTo (fibrewise X f) (offZero X V) (offZero X V') :=
  fun p hp => mem_offZero_iff.2 (hf (show p.2 ∈ ({0}ᶜ : Set V) from hp))

/-- An isomorphism of vector spaces keeps the vectors other than zero. -/
theorem mapsTo_equiv {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (e : V ≃L[ℝ] V') : MapsTo (e : C(V, V')) ({0}ᶜ : Set V) ({0}ᶜ : Set V') :=
  fun _ hv h => hv (e.map_eq_zero_iff.1 h)

/-- An isomorphism of the fibres induces isomorphisms in the cohomology of the products. -/
theorem bijective_map_fibrewise {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (e : V ≃L[ℝ] V') (m : ℕ) :
    Function.Bijective
      (map R R m (fibrewise X (e : C(V, V'))) (mapsTo_fibrewise X (mapsTo_equiv e))) :=
  bijective_map_of_inverse R R m _ (fibrewise X (e.symm : C(V', V))) _
    (mapsTo_fibrewise X (mapsTo_equiv e.symm))
    (ContinuousMap.ext fun p => Prod.ext rfl (e.symm_apply_apply p.2))
    (ContinuousMap.ext fun p => Prod.ext rfl (e.apply_symm_apply p.2))

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
  (hk : Module.finrank ℝ V = k)

include hk

/-- **Vanishing below the dimension.**  The cohomology of `X × V` relative to the pairs with a
vector other than zero vanishes below the dimension of `V`. -/
theorem subsingleton_offZero {m : ℕ} (hm : m < k) :
    Subsingleton (relativeCohomology R (X × V) R (offZero X V) m) := by
  have e : V ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hk])
  have := subsingleton_offZero_fin R k X m hm
  exact (bijective_map_fibrewise R X e m).surjective.subsingleton

/-- **Detection on the fibres.**  In the degree of the dimension of `V` a class of `X × V`
relative to the pairs with a vector other than zero is zero when its restriction to every fibre
is. -/
theorem eq_zero_of_forall_fibreMap (c : relativeCohomology R (X × V) R (offZero X V) k)
    (h : ∀ x, map R R k (fibreMap V x) (mapsTo_fibreMap V x) c = 0) : c = 0 := by
  have e : V ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hk])
  obtain ⟨c', rfl⟩ := (bijective_map_fibrewise R X e k).2 c
  rw [eq_zero_of_forall_fibreMap_fin R k X c' fun x => ?_, map_zero]
  have h1 : MapsTo ((fibrewise X (e : C(V, Fin k → ℝ))).comp (fibreMap V x)) ({0}ᶜ : Set V)
      (offZero X (Fin k → ℝ)) := (mapsTo_fibrewise X (mapsTo_equiv e)).comp (mapsTo_fibreMap V x)
  have h2 : MapsTo (((fibrewise X (e : C(V, Fin k → ℝ))).comp (fibreMap V x)).comp
      (e.symm : C(Fin k → ℝ, V))) ({0}ᶜ : Set (Fin k → ℝ)) (offZero X (Fin k → ℝ)) :=
    h1.comp (mapsTo_equiv e.symm)
  have hx := h x
  rw [map_map R R k _ (fibreMap V x) _ _ c' h1] at hx
  have hx' := congrArg (map R R k (e.symm : C(Fin k → ℝ, V)) (mapsTo_equiv e.symm)) hx
  rw [map_map R R k _ (e.symm : C(Fin k → ℝ, V)) h1 _ c' h2, map_zero] at hx'
  refine Eq.trans (LinearMap.congr_fun (map_congr R R k _ h2 ?_) c') hx'
  exact ContinuousMap.ext fun v => Prod.ext rfl (e.apply_symm_apply v).symm

end VectorSpace

end ComparisonTheorems.FramingNumber
