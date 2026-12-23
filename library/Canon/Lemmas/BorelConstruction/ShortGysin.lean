/-
Gysin sequences between Borel constructions.
-/
import Canon.Lemmas.BorelConstruction.Chart
import Canon.Lemmas.OpenCochains.ZeroSection
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Gysin sequences between Borel constructions

An equivariant open embedding `j : Y → W` gives a homeomorphism of `EG ×_G Y` onto the classes of
the pairs with second component in its image.  If a bundle `q : W → B` with a Thom cocycle has
complement `D ≅ Y` and the pull-back along `f : Y → B` is onto, the Gysin sequence is short
exact.  The pull-back to a contractible space is always onto.

## Main definitions

* `BorelChart.imageHomeomorph`; `OpenCochains.IsShortGysin f e`.

## Main results

* `OpenCochains.HasThomIso.isShortGysin`, `OpenCochains.surjective_map_of_contractible`.
-/

open MilnorJoin MulAction Set Topology AlgebraicTopology

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Y W : Type}
  [TopologicalSpace Y] [TopologicalSpace W] [MulAction G Y] [MulAction G W] [ContinuousSMul G W]
  {j : C(Y, W)}

/-- The map of an equivariant open embedding is an open embedding. -/
theorem isOpenEmbedding_mapSpace (hj : IsOpenEmbedding j)
    (hjG : ∀ (g : G) y, j (g • y) = g • j y) : IsOpenEmbedding (mapSpace j hjG) := by
  refine .of_continuous_injective_isOpenMap (mapSpace j hjG).continuous (fun a b hab => ?_)
    fun U hU => ?_
  · obtain ⟨e, x, rfl⟩ := exists_mk a
    obtain ⟨e', x', rfl⟩ := exists_mk b
    obtain ⟨g, hg, hgx⟩ := mk_eq_mk_iff.1 hab
    exact mk_eq_mk_iff.2 ⟨g, hg, hj.injective (by rw [hjG]; exact hgx)⟩
  · have hm : IsOpenMap fun p : Point G × Y =>
        (BorelConstruction.mk p.1 (j p.2) : borelSpace G W) :=
      isOpenQuotientMap_mk.isOpenMap.comp (IsOpenMap.id.prodMap hj.isOpenMap)
    have e : mapSpace j hjG '' U = (fun p : Point G × Y =>
        (BorelConstruction.mk p.1 (j p.2) : borelSpace G W)) ''
          ((fun p : Point G × Y => BorelConstruction.mk p.1 p.2) ⁻¹' U) := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨e, x, rfl⟩ := exists_mk y
        exact ⟨(e, x), hy, rfl⟩
      · rintro ⟨⟨e, x⟩, hy, rfl⟩
        exact ⟨_, hy, rfl⟩
    rw [e]
    exact hm _ (hU.preimage continuous_mk)

omit [IsTopologicalGroup G] [ContinuousSMul G W] in
/-- The classes over the image. -/
theorem range_mapSpace (hjG : ∀ (g : G) y, j (g • y) = g • j y) {D : Set W} (hD : range j = D) :
    range (mapSpace j hjG) = subset (G := G) D := by
  subst hD
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨e, x, rfl⟩ := exists_mk y
    exact ⟨(e, j x), ⟨trivial, x, rfl⟩, rfl⟩
  · rintro ⟨⟨e, _⟩, ⟨-, x, rfl⟩, rfl⟩
    exact ⟨BorelConstruction.mk e x, rfl⟩

/-- **The Borel construction of an invariant open part.** -/
noncomputable def imageHomeomorph (hj : IsOpenEmbedding j)
    (hjG : ∀ (g : G) y, j (g • y) = g • j y) {D : Set W} (hD : range j = D) :
    borelSpace G Y ≃ₜ ↥(subset (G := G) D) :=
  (isOpenEmbedding_mapSpace hj hjG).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_mapSpace hjG hD))

end BorelChart

namespace OpenCochains

variable {R : Type} [CommRing R] {B W Y : Type} [TopologicalSpace B] [TopologicalSpace W]
  [TopologicalSpace Y] {q : C(W, B)} {D : Set W}

/-- The short exact form of a Gysin sequence. -/
structure IsShortGysin {m : ℕ} (f : C(Y, B)) (e : singularCohomologyB R B R m) : Prop where
  /-- Below the degree of the class the pull-back is injective. -/
  low : ∀ n, n < m → Function.Injective (singularCohomologyB.map R R n f)
  /-- The kernel of the pull-back consists of the multiples of the class. -/
  ker : ∀ n (b : singularCohomologyB R B R (n + m)),
    singularCohomologyB.map R R (n + m) f b = 0 ↔
      ∃ a, cupProductB (LinearMap.mul R R) a e = b
  /-- The product with the class is injective. -/
  inj : ∀ n, Function.Injective fun a : singularCohomologyB R B R n =>
    cupProductB (LinearMap.mul R R) a e

/-- **The short Gysin sequence.** -/
theorem HasThomIso.isShortGysin {k : ℕ} {η : relativeCocycles R W R D (k + 1)}
    (h : HasThomIso q η) {z : C(B, W)} (hz : q.comp z = ContinuousMap.id B)
    (hzq : (z.comp q).Homotopic (ContinuousMap.id W)) (φ : Y ≃ₜ ↥D) {f : C(Y, B)}
    (hf : ∀ y, f y = q (φ y).1) (hsurj : ∀ n, Function.Surjective (singularCohomologyB.map R R n f))
    {e : singularCohomologyB R B R (k + 1)} (he : eulerClass z η = e) : IsShortGysin f e := by
  have key : ∀ n (b : singularCohomologyB R B R n), singularCohomologyB.map R R n f b =
      singularCohomologyB.map R R n (φ : C(Y, ↥D)) (pullToComplement R q D n b) := fun n b => by
    rw [pullToComplement, singularCohomologyB.map_map]
    exact congrArg (fun g => singularCohomologyB.map R R n g b) (ContinuousMap.ext hf)
  have hinj : ∀ n, Function.Injective (singularCohomologyB.map R R n (φ : C(Y, ↥D))) := fun n =>
    Function.LeftInverse.injective (g := singularCohomologyB.map R R n (φ.symm : C(↥D, Y)))
      fun b => by
        rw [singularCohomologyB.map_map, show (φ : C(Y, ↥D)).comp (φ.symm : C(↥D, Y)) =
          ContinuousMap.id ↥D from ContinuousMap.ext φ.apply_symm_apply, singularCohomologyB.map_id]
        rfl
  subst he
  refine ⟨fun n hn a b hab => ?_, fun n b => ?_, fun n => ?_⟩
  · rw [key, key] at hab
    exact h.injective_pullToComplement hz (by omega) (hinj n hab)
  · rw [key, ← h.pullToComplement_eq_zero_iff hz hzq b]
    exact (injective_iff_map_eq_zero' _).1 (hinj _) _
  · refine h.injective_cup_eulerClass hzq fun x => ?_
    obtain ⟨b, hb⟩ := hsurj (n + k) (singularCohomologyB.map R R (n + k) (φ : C(Y, ↥D)) x)
    exact ⟨b, hinj _ ((key _ b).symm.trans hb)⟩

/-- The pull-back to a contractible space is onto. -/
theorem surjective_map_of_contractible [ContractibleSpace Y] (f : C(Y, B)) :
    ∀ n, Function.Surjective (singularCohomologyB.map R R n f)
  | 0 => fun y => by
    obtain ⟨r, rfl⟩ : ∃ r : R,
        (Submodule.Quotient.mk (constantCocycle R Y r) : singularCohomologyB R Y R 0) = y :=
      ⟨singularCohomologyZeroEquivOfPathConnected R Y R y,
        (singularCohomologyZeroEquivOfPathConnected R Y R).injective
          (singularCohomologyZeroEquivOfPathConnected_mk _ (Classical.arbitrary Y))⟩
    exact ⟨Submodule.Quotient.mk (constantCocycle R B r), by
      rw [singularCohomologyB.map_mk]; rfl⟩
  | n + 1 => fun y =>
    ⟨0, (subsingleton_singularCohomology_of_contractibleSpace R Y R n.succ_ne_zero).elim _ _⟩

end OpenCochains
