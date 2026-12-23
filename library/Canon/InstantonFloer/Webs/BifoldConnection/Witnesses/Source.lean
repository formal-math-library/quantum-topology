/-
Bifold connections marked by a bundle, and the marked connections of the library.
-/
import Canon.InstantonFloer.Webs.BifoldConnection.Witnesses.OpenPart

/-!
# Connections marked by a bundle

Kronheimer and Mrowka mark a bifold connection `(E, A)` by an isomorphism `σ` from a given `SO(3)`
bundle over the regular part of a region `U` to `E`, and ask of an isomorphism `τ` that `σ⁻¹ τ σ'`
lifts to the gauge group of determinant one.  Let the given bundle have a lift to `SU(2)` off a
submanifold `w` of codimension two with monodromy `-1` around it.  Then `σ` carries this lift to
`E`, and the connections so marked are marked connections by the data `(U, w)`.

## Main definitions

* `InstantonWeb.BundleMarking.Connection`: connections marked by a bundle.
* `InstantonWeb.BundleMarking.Connection.IsIso`: their isomorphisms.

## Main results

* `InstantonWeb.BundleMarking.exists_markedConnection`: such connections are marked connections,
  with the same isomorphisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace InstantonWeb.BundleMarking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {U w : Set M}

/-- A bifold connection marked by the bundle `P` over the regular part of `U`. -/
structure Connection (P : BifoldBundle A) (U : Set M) where
  /-- The bundle. -/
  bundle : BifoldBundle A
  /-- The connection. -/
  form : FrameOneForm A
  /-- The connection is a bifold connection. -/
  isConnection : bundle.IsConnection form
  /-- The marking `σ`. -/
  marking : FrameZeroForm A
  /-- It is an isomorphism from `P` to the bundle over the regular part of `U`. -/
  isIsoOver : IsIsoOver P bundle (U \ S) marking

/-- The isomorphism `τ` from the bundle of `c'` to that of `c` carries the connections into each
other, and the automorphism `σ⁻¹ τ σ'` of the marking bundle lifts to a section of the associated
bundle with fibre `SU(2)`. -/
def Connection.IsIso (c' c : Connection P U) (τ : FrameZeroForm A) : Prop :=
  c'.bundle.IsBundleIso c.bundle τ ∧ Carries τ c'.form c.form ∧
    ∃ g, IsSpinSection P (U \ S) (fun i x => star (c.marking i x) * τ i x * c'.marking i x) g

/-- A section over a set is one over each smaller set. -/
theorem IsSpinSection.mono {T T' : Set M} {τ : FrameZeroForm A} {g : A.Index → Coord n → ℍ[ℝ]}
    (h : IsSpinSection P T τ g) (hT : T' ⊆ T) : IsSpinSection P T' τ g where
  continuousOn i := (h.continuousOn i).mono fun _ hx => ⟨hx.1, hT hx.2⟩
  liftsRotation i x hx hm := h.liftsRotation i x hx (hT hm)
  mul_eq i j x y hx hy e hm := h.mul_eq i j x y hx hy e (hT hm)

/-- **Isomorphisms.** Let `σ` and `σ'` carry a marked lift of `P` to lifts of `Q` and `Q'`.  An
isomorphism `τ` from `Q'` to `Q` extends to these exactly if `σ⁻¹ τ σ'` lifts over the whole marked
region to a section of the associated bundle with fibre `SU(2)`. -/
theorem isCompatible_iff_of_carried [IsManifold I ∞ M] {Q Q' : BifoldBundle A} {R : Set M}
    {L₀ : SpinLift P R} (h₀ : L₀.IsMarking U w) {L : SpinLift Q R} {L' : SpinLift Q' R}
    {σ σ' τ : FrameZeroForm A} (hσ : IsIsoOver P Q (U \ S) σ) (hσ' : IsIsoOver P Q' (U \ S) σ')
    (hτ : IsIsoOver Q' Q (U \ S) τ) (h : L₀.IsCompatible L R σ) (h' : L₀.IsCompatible L' R σ') :
    L'.IsCompatible L R τ ↔
      ∃ g, IsSpinSection P (U \ S) (fun i x => star (σ i x) * τ i x * σ' i x) g := by
  obtain ⟨hU, e, hR⟩ := isOpen_of_isMarking h₀
  have hO : Disjoint ((⟨U \ S, hU⟩ : Opens M) : Set M) S := disjoint_sdiff_left
  have hRU : R ⊆ U \ S := e ▸ sdiff_subset
  have hρ : IsIsoOver P P (U \ S) fun i x => star (σ i x) * τ i x * σ' i x := by
    simpa only [mul_assoc] using (hσ'.mul hτ).mul hσ.star
  rw [← e] at hR
  constructor
  · intro hL
    have h1 := hσ.star.isCompatible_trans hO subset_rfl hRU (hτ.isCompatible_trans hO subset_rfl hRU
      h' hL) (hσ.isCompatible_symm hO hRU h)
    obtain ⟨g, hg⟩ := exists_isSpinSection (hρ.mono hRU) L₀ subset_rfl
      (by simpa only [mul_assoc] using h1)
    exact IsSpinSection.exists_extension (w := w) hρ hU (e ▸ hR)
      (fun m hm => ⟨_, (h₀.2 m ⟨⟨hm.2, hm.1.1⟩, hm.1.2⟩).1⟩) (e ▸ hg)
  · rintro ⟨g, hg⟩
    have h1 := hσ.isCompatible_trans hO subset_rfl hRU (hρ.isCompatible_trans hO subset_rfl hRU
      (hσ'.isCompatible_symm hO hRU h') ((hg.mono hRU).isCompatible L₀)) h
    refine isCompatible_congr (fun i x hx hm => ?_) h1
    have k := mul_star_of_isRotation (hσ.isRotation i x hx (hRU hm))
    have k' := mul_star_of_isRotation (hσ'.isRotation i x hx (hRU hm))
    calc σ i x * (star (σ i x) * τ i x * σ' i x * star (σ' i x))
        = σ i x * star (σ i x) * τ i x * (σ' i x * star (σ' i x)) := by simp only [mul_assoc]
      _ = τ i x := by rw [k, k', one_mul, mul_one]

/-- **Connections marked by a bundle are marked connections.**  If the marking bundle has a lift
with monodromy `-1` around `w`, then the connections marked by it are marked connections by
`(U, w)`, with the same isomorphisms.  The marking `σ` carries the lift of the marking bundle. -/
theorem exists_markedConnection [IsManifold I ∞ M] {L₀ : SpinLift P (U \ (S ∪ w))}
    (h₀ : L₀.IsMarking U w) : ∃ F : Connection P U → MarkedConnection A U w,
      (∀ c, (F c).bundle = c.bundle ∧ (F c).form = c.form ∧
        L₀.IsCompatible (F c).spin (U \ (S ∪ w)) c.marking) ∧
          ∀ c' c τ, (F c').IsIso (F c) τ ↔ c'.IsIso c τ := by
  have hRU : U \ (S ∪ w) ⊆ U \ S := sdiff_subset_sdiff_right subset_union_left
  choose L hL using fun c : Connection P U => BifoldConnection.exists_carriedLift (Q := c.bundle) L₀
    (fun i => ((c.isIsoOver.mono hRU).contDiffOn i).continuousOn) (c.isIsoOver.mono hRU).isRotation
    fun i j x y hx hy hm he => (c.isIsoOver.mono hRU).transition_mul i j x y hx hy he hm
  refine ⟨fun c => ⟨c.bundle, c.form, c.isConnection, L c, c.isIsoOver.isMarking (hL c) h₀⟩,
    fun c => ⟨rfl, rfl, hL c⟩, fun c' c τ => and_congr_right fun hτ => and_congr_right fun _ => ?_⟩
  exact isCompatible_iff_of_carried h₀ c.isIsoOver c'.isIsoOver (.of_isBundleIso hτ) (hL c) (hL c')

end InstantonWeb.BundleMarking
