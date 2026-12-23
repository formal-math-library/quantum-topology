/-
Motions of representations read on tuples keep invariant sets in families with all velocities.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CentralFamily
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairMotions
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairTwists
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.Lie.RepresentationDifferential

/-!
# Motions of representations and families with all velocities

A map of tuples of group elements that a smooth map of tuples of matrices extends, with an inverse
of the same kind that keeps the value of the relator of every tuple, carries the velocities of
representations onto those at the moved representation: a smooth family of representations
whose velocities are all cocycles is carried to such a family.  So null sets of classes stay null
along composites of such maps, and composites of maps that keep a set of classes outside null sets
keep it for almost every parameter of a family with all velocities.

## Main results

* `Goldman.CompactErgodicity.Orbit.forall_cocycle_velocity_of_tupleMap`: moved families keep all
  velocities.
* `Goldman.CompactErgodicity.Orbit.forall_cocycle_velocity_pairMotion`: so do the motions of
  words of twists of neighbouring handles.
* `Goldman.CompactErgodicity.Orbit.forall_pairMotion_mem_iff_ae`: words of twists of neighbouring
  handles keep an invariant set of classes along families with all velocities.
-/

open Filter Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

section TupleMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

omit [FiniteDimensional ℝ E] in
/-- **The velocity of the relator** along a curve of tuples through the values of `φ` is the
relator differential at `φ` of the velocities of the entries. -/
theorem rightLogDeriv_lift_freeRelator {φ : π →* G} {y : ℝ → Fin g ⊕ Fin g → G}
    (hy : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => y t s) 0) (h0 : y 0 = genValues e φ) :
    rightLogDeriv 𝓘(ℝ, E) (fun t => FreeGroup.lift (y t) (freeRelator g)) 0 1 =
      relatorDifferential (adjointSurfaceRep φ e) (surfaceA g) (surfaceB g)
        (fun l => rightLogDeriv 𝓘(ℝ, E) (fun t => y t (.inl l)) 0 1,
          fun l => rightLogDeriv 𝓘(ℝ, E) (fun t => y t (.inr l)) 0 1) := by
  have hw : ∀ w, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => FreeGroup.lift (y t) w) 0 := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simpa using contMDiffAt_const
    | of s => simpa using hy s
    | inv_of s _ => simpa using (hy s).inv
    | mul v w hv hw =>
      simp only [map_mul]
      exact hv.mul hw
  refine (relatorDifferential_apply_cocycle (ρ := (chartAdRep 𝓘(ℝ, E)).comp (FreeGroup.lift (y 0)))
    (a := fun l => FreeGroup.of (Sum.inl l)) (b := fun l => FreeGroup.of (Sum.inr l))
    (u := fun w => rightLogDeriv 𝓘(ℝ, E) (fun t => FreeGroup.lift (y t) w) 0 1) fun a b => ?_).trans
      ?_
  · simp [rightLogDeriv_map_mul 𝓘(ℝ, E) hw, -map_mul]
  · have hq : ∀ w : FreeGroup (Fin g ⊕ Fin g), FreeGroup.lift (y 0) w =
        φ (e.symm (PresentedGroup.mk {SurfaceGroup.relator g} w)) := fun w => by
      rw [h0, apply_symm_mk]
    have hgen : ∀ s, PresentedGroup.mk {SurfaceGroup.relator g} (FreeGroup.of s) =
        PresentedGroup.of s := fun s => rfl
    simp [relatorDifferential, adjointSurfaceRep, hq, map_commutatorPrefix, Function.comp_def,
      map_commutatorElement, surfaceA, surfaceB, hgen, chartAd_mul]
    rfl

omit [FiniteDimensional ℝ E] in
/-- A curve of tuples through the values of `φ` whose relator is at rest has the velocity of a
cocycle. -/
theorem exists_cocycle_of_curve {φ : π →* G} {y : ℝ → Fin g ⊕ Fin g → G}
    (hy : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => y t s) 0) (h0 : y 0 = genValues e φ)
    (hrel : rightLogDeriv 𝓘(ℝ, E) (fun t => FreeGroup.lift (y t) (freeRelator g)) 0 1 = 0) :
    ∃ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (φ a) (u b)) ∧
      ∀ s, u (e.symm (PresentedGroup.of s)) = rightLogDeriv 𝓘(ℝ, E) (fun t => y t s) 0 1 := by
  obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := adjointSurfaceRep φ e) _
    ((rightLogDeriv_lift_freeRelator e hy h0).symm.trans hrel)
  refine ⟨fun γ => u (e γ), fun a b => ?_, fun s => ?_⟩
  · simp [hu, adjointSurfaceRep]
  · rcases s with l | l
    · simpa [surfaceA] using (huv l).1
    · simpa [surfaceB] using (huv l).2

variable [CompactSpace G] [T2Space G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] {ι : G →* A} (hι : Continuous ι) (hinj : Injective ι)

include hι in
/-- The matrices of a smooth family are smooth. -/
theorem contDiffAt_rep_tuple {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P → Fin g ⊕ Fin g → G} {p : P}
    (hx : ∀ s, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => x q s) p) :
    ContDiffAt ℝ ∞ (fun q s => ι (x q s)) p :=
  contDiffAt_pi' fun s => ((contMDiff_rep hι).contMDiffAt.comp p (hx s)).contDiffAt

include hι hinj in
/-- A map of tuples that a smooth map of tuples of matrices extends carries smooth families to
smooth families. -/
theorem contMDiffAt_tupleMap {m : (Fin g ⊕ Fin g → G) → Fin g ⊕ Fin g → G}
    {Ψ : (Fin g ⊕ Fin g → A) → Fin g ⊕ Fin g → A} (hΨ : ContDiff ℝ ∞ Ψ)
    (hm : ∀ x, (fun s => ι (m x s)) = Ψ fun s => ι (x s))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P → Fin g ⊕ Fin g → G} {p : P}
    (hx : ∀ s, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => x q s) p) (s : Fin g ⊕ Fin g) :
    ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => m (x q) s) p := by
  have h : ContDiffAt ℝ ∞ (fun q => ι (m (x q) s)) p :=
    (contDiffAt_pi.1 (hΨ.contDiffAt.comp p (contDiffAt_rep_tuple hι hx)) s).congr_of_eventuallyEq
      (Eventually.of_forall fun q => congrFun (hm (x q)) s)
  exact contMDiffAt_of_rep_comp hι hinj
    ((hι.isClosedEmbedding hinj).isInducing.continuousAt_iff.2 h.continuousAt) h

include hι in
/-- The velocity of the matrices of a family. -/
theorem fderiv_rep_tuple {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P → Fin g ⊕ Fin g → G} {p : P}
    (hx : ∀ s, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => x q s) p) (v : P) :
    fderiv ℝ (fun q s => ι (x q s)) p v =
      fun s => repDeriv ι (rightLogDeriv 𝓘(ℝ, E) (fun q => x q s) p v) * ι (x p s) := by
  rw [(hasFDerivAt_pi.2 fun s => hasFDerivAt_rep_comp_right hι (hx s)).fderiv]
  funext s
  simp [rightLogDeriv]

include hι hinj in
/-- **Moved families keep all velocities.**  Let the maps `m`, `m'` of tuples be extended by smooth
maps of tuples of matrices, let `m ∘ m' = id` and let `m'` keep the value of the relator of every
tuple.  A family of representations whose velocities at `p` are all cocycles, moved by `m`, has
again all cocycles as velocities at `p`. -/
theorem forall_cocycle_velocity_of_tupleMap {m m' : (Fin g ⊕ Fin g → G) → Fin g ⊕ Fin g → G}
    {Ψ Ψ' : (Fin g ⊕ Fin g → A) → Fin g ⊕ Fin g → A} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨ' : ContDiff ℝ ∞ Ψ') (hm : ∀ x, (fun s => ι (m x s)) = Ψ fun s => ι (x s))
    (hm' : ∀ x, (fun s => ι (m' x s)) = Ψ' fun s => ι (x s)) (hmm' : ∀ x, m (m' x) = x)
    (hm'm : ∀ x, m' (m x) = x)
    (hR : ∀ x, FreeGroup.lift (m' x) (freeRelator g) = FreeGroup.lift x (freeRelator g))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {τ τ' : P → π →* G} {p : P}
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => τ q γ) p)
    (hmove : ∀ q, genValues e (τ' q) = m (genValues e (τ q)))
    (hfull : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ p a) (u b)) →
      ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) p v) :
    (∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => τ' q γ) p) ∧
      ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ' p a) (u b)) →
        ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ' q γ) p v := by
  have hgen : ∀ s, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => genValues e (τ q) s) p :=
    fun s => hτ _
  have hgen' : ∀ s, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => genValues e (τ' q) s) p :=
    fun s => by simpa only [hmove] using contMDiffAt_tupleMap hι hinj hΨ hm hgen s
  have hτ' : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => τ' q γ) p := fun γ => by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
    obtain rfl : γ = e.symm (PresentedGroup.mk _ w) := e.eq_symm_apply.2 hw.symm
    clear hw
    simp only [apply_symm_mk]
    induction w using FreeGroup.induction_on with
    | C1 => simpa using contMDiffAt_const
    | of s => simpa using hgen' s
    | inv_of s _ => simpa using (hgen' s).inv
    | mul v w hv hw =>
      simp only [map_mul]
      exact hv.mul hw
  refine ⟨hτ', fun u hu => ?_⟩
  obtain ⟨ex, -, hexs, hex0, -, -, -, hexd⟩ := exists_smooth_exponential (E := E) hι hinj
  -- a curve of tuples with velocity `u`, and the curve that `m'` makes of it
  let η : Fin g ⊕ Fin g → E := fun s => u (e.symm (PresentedGroup.of s))
  let y : ℝ → Fin g ⊕ Fin g → G := fun t s => ex (t • η s) * genValues e (τ' p) s
  have hexη : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => ex (t • η s)) 0 := fun s =>
    (hexs _).comp (0 : ℝ) (contDiff_id.smul contDiff_const).contDiffAt.contMDiffAt
  have hy : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => y t s) 0 := fun s =>
    (hexη s).mul contMDiffAt_const
  have hy0 : y 0 = genValues e (τ' p) := by simp [y, hex0]
  have hyd : ∀ s, rightLogDeriv 𝓘(ℝ, E) (fun t => y t s) 0 1 = η s := fun s => by
    rw [rightLogDeriv_mul_const 𝓘(ℝ, E) (hexη s), hexd]
  have hy' := contMDiffAt_tupleMap hι hinj hΨ' hm' hy
  have hy'0 : m' (y 0) = genValues e (τ p) := by rw [hy0, hmove, hm'm]
  have hrel : rightLogDeriv 𝓘(ℝ, E) (fun t => FreeGroup.lift (y t) (freeRelator g)) 0 1 = 0 := by
    rw [rightLogDeriv_lift_freeRelator e hy hy0]
    simp only [hyd, η]
    refine (relatorDifferential_apply_cocycle (ρ := adjointSurfaceRep (τ' p) e) (a := surfaceA g)
      (b := surfaceB g) (u := fun w => u (e.symm w))
      fun a b => by simp [hu, adjointSurfaceRep]).symm.trans
        ?_
    rw [commutatorPrefix_surface]
    have h1 := hu 1 1
    simpa using h1
  obtain ⟨u', hu', huv'⟩ := exists_cocycle_of_curve e (φ := τ p) (y := fun t => m' (y t))
    hy' hy'0 (by simpa only [hR] using hrel)
  obtain ⟨v, hv⟩ := hfull u' hu'
  refine ⟨v, ?_⟩
  -- the two velocities agree on the generators
  let mat : (Fin g ⊕ Fin g → G) → Fin g ⊕ Fin g → A := fun x s => ι (x s)
  have hd : DifferentiableAt ℝ Ψ (mat (genValues e (τ p))) := hΨ.differentiable (by simp) _
  have h1 : fderiv ℝ (fun q => mat (genValues e (τ' q))) p v =
      fderiv ℝ Ψ (mat (genValues e (τ p)))
        (fderiv ℝ (fun q => mat (genValues e (τ q))) p v) := by
    rw [show (fun q => mat (genValues e (τ' q))) = Ψ ∘ fun q => mat (genValues e (τ q)) from
        funext fun q => by simp only [mat, hmove]; exact hm _,
      fderiv_comp p hd ((contDiffAt_rep_tuple hι hgen).differentiableAt (by simp))]
    rfl
  have h2 : fderiv ℝ (fun t => mat (y t)) 0 1 =
      fderiv ℝ Ψ (mat (genValues e (τ p))) (fderiv ℝ (fun t => mat (m' (y t))) 0 1) := by
    rw [show (fun t => mat (y t)) = Ψ ∘ fun t => mat (m' (y t)) from
        funext fun t => by simp only [mat, comp_apply, ← hm, hmm'],
      fderiv_comp 0 (by rwa [hy'0])
        ((contDiffAt_rep_tuple hι hy').differentiableAt (by simp)), hy'0]
    rfl
  have hsame : ∀ s, u (e.symm (PresentedGroup.of s)) =
      rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ' q) s) p v := fun s => by
    have h : fderiv ℝ (fun q => mat (genValues e (τ q))) p v =
        fderiv ℝ (fun t => mat (m' (y t))) 0 1 := by
      rw [fderiv_rep_tuple hι hgen, fderiv_rep_tuple hι hy']
      funext s
      rw [hy'0, ← huv', hv]
      rfl
    have h' := congrFun ((h2.trans (h ▸ h1.symm : _)).symm) s
    rw [fderiv_rep_tuple hι hgen', fderiv_rep_tuple hι hy] at h'
    simp only [hy0, hyd] at h'
    refine repDeriv_injective hι hinj ?_
    have h'' := congrArg (· * ι (genValues e (τ' p) s)⁻¹) h'
    simpa [η, mul_assoc, ← map_mul] using h''.symm
  intro γ
  have hwc : ∀ a b, rightLogDeriv 𝓘(ℝ, E) (fun q => τ' q (a * b)) p v =
      rightLogDeriv 𝓘(ℝ, E) (fun q => τ' q a) p v +
        chartAd 𝓘(ℝ, E) (τ' p a) (rightLogDeriv 𝓘(ℝ, E) (fun q => τ' q b) p v) := fun a b =>
    DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hτ' a b) v
  have hext := surfaceCocycle_ext (ρ := adjointSurfaceRep (τ' p) e) (u := fun w => u (e.symm w))
    (v := fun w => rightLogDeriv 𝓘(ℝ, E) (fun q => τ' q (e.symm w)) p v)
    (fun a b => by simp [hu, adjointSurfaceRep])
    (fun a b => by simpa [adjointSurfaceRep] using hwc (e.symm a) (e.symm b))
    fun l => ⟨hsame (.inl l), hsame (.inr l)⟩
  simpa using congrFun hext (e γ)

end TupleMaps

/-- The twists of a pair of handles, read in a unitary representation. -/
theorem withPair_twistBy_comp {G M : Type*} [Group G] [NormedRing M] [StarRing M] (ι : G →* M)
    (hstar : ∀ k, star (ι k) = ι k⁻¹) {g : ℕ} {p : Fin g × Fin g} (hp : p.1 ≠ p.2)
    (x : Fin g ⊕ Fin g → G) (k : G) (i : Fin 5) :
    withPair p (ι ∘ x) (twistBy i (ι k) (pairValues p (ι ∘ x))) = ι ∘
      ![update x (.inr p.1) (x (.inr p.1) * k), update x (.inl p.1) (x (.inl p.1) * k),
        update x (.inr p.2) (x (.inr p.2) * k), update x (.inl p.2) (x (.inl p.2) * k),
        update (update (update x (.inl p.1) (x (.inl p.1) * k)) (.inr p.1)
          (k⁻¹ * x (.inr p.1) * k)) (.inl p.2) (k⁻¹ * x (.inl p.2))] i := by
  obtain ⟨a, b⟩ := p
  funext s
  fin_cases i <;> rcases s with l | l <;> rcases eq_or_ne l a with rfl | h1 <;>
    rcases eq_or_ne l b with rfl | h2 <;>
    simp_all [withPair, twistBy, pairValues, update]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (hg : 2 ≤ g)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  (hval : ∀ e : π ≃* SurfaceGroup g, ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ) (A : Set (HomConj π G))
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w) (hΛa : AnalyticOnNhd ℝ Λ univ)

variable {Φ : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) × ℝ) →
    (π →* G) → (π →* G)}
  (hΦ : ∀ w ψ, ι ∘ genValues e (Φ w ψ) =
    w.foldr (fun q y => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 y) (ι ∘ genValues e ψ))
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] {V : Set X}
  (hV : IsOpen V) {τ : X → (π →* G)}
  (hτ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => τ q γ) y)
  (hfull : ∀ y ∈ V, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
    ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y v)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [ConnectedSpace G] in
include hι hinj hu hΛ hΛa hΦ in
/-- **Words of twists carry all velocities.**  A smooth family of representations whose velocities
at a parameter are all cocycles is moved by a word of twists of neighbouring handles to such a
family. -/
theorem forall_cocycle_velocity_pairMotion {σ : X → (π →* G)} {y : X}
    (hσ : ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => σ q γ) y)
    (hσ' : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (σ y a) (u b)) →
      ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) y v)
    (w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) × ℝ)) :
    (∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => Φ w (σ q) γ) y) ∧
      ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (Φ w (σ y) a) (u b)) →
        ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => Φ w (σ q) γ) y v := by
  induction w with
  | nil =>
    have h0 : ∀ ψ, Φ [] ψ = ψ := fun ψ =>
      genValues_injective e (hinj.comp_left (by simp [hΦ]))
    simp only [h0]
    exact ⟨hσ, hσ'⟩
  | cons q w ih =>
    obtain ⟨⟨p, i, v⟩, t⟩ := q
    choose m hm _ using fun x => exists_tuple_eq_move hι hinj hu hΛ x [((p, i, v), t)]
    choose m' hm' hR using fun x => exists_tuple_eq_move hι hinj hu hΛ x [((p, i, v), -t)]
    simp only [List.foldr_cons, List.foldr_nil] at hm hm'
    have hskew := star_repDeriv (E := E) hι hinj hu
    have hflow : ∀ s, ContDiff ℝ ∞ fun x : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ =>
        pairFlow (repDeriv ι) (fun v M => Λ M v) (p, i, v) s x := fun s =>
      contDiff_iff_contDiffAt.2 fun x =>
        ((analyticOnNhd_pairFlow (fun v M hM =>
          ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M hM)) (p, i, v) (s, x)
            (mem_univ _)).contDiffAt).comp (f := fun x => (s, x)) x
          (contDiffAt_const.prodMk contDiffAt_id)
    refine forall_cocycle_velocity_of_tupleMap e hι hinj (hflow t) (hflow (-t)) hm hm'
      (fun x => hinj.comp_left ?_) (fun x => hinj.comp_left ?_) hR
      (τ := fun q => Φ w (σ q)) (τ' := fun q => Φ (((p, i, v), t) :: w) (σ q)) ih.1
      (fun q => hinj.comp_left ?_) ih.2
    · show ι ∘ m (m' x) = ι ∘ x
      rw [hm, hm']
      simpa using pairFlow_neg_pairFlow hskew (p, i, v) (-t) (ι ∘ x)
    · show ι ∘ m' (m x) = ι ∘ x
      rw [hm', hm]
      exact pairFlow_neg_pairFlow hskew (p, i, v) t (ι ∘ x)
    · show ι ∘ _ = ι ∘ _
      rw [hm, hΦ, hΦ, List.foldr_cons]

include hBc hB hsym hpos hg hcyc hν hval hfin hsq hι hinj hu hΛ hΛa hΦ hV hτ hfull in
/-- **Words of twists keep invariant sets along families with all velocities.**  A family of
representations all of whose velocities are cocycles, moved by a word of twists of neighbouring
handles, is again such a family, and for almost every parameter the moved class lies in an
invariant set if and only if the class does. -/
theorem forall_pairMotion_mem_iff_ae :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    MeasurableSet A → (∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A =ᵐ[ν] A) →
      ∀ w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) × ℝ),
        (∀ y ∈ V, (∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => Φ w (τ q) γ) y) ∧
          ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (Φ w (τ y) a) (u b)) →
            ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => Φ w (τ q) γ) y v) ∧
        μ {y ∈ V | ¬(HomConj.mk (Φ w (τ y)) ∈ A ↔ HomConj.mk (τ y) ∈ A)} = 0 := by
  intro hA hAinv w
  have hext : ∀ {φ φ' : π →* G}, ι ∘ genValues e φ = ι ∘ genValues e φ' → φ = φ' := fun h =>
    genValues_injective e (hinj.comp_left h)
  induction w with
  | nil =>
    have h0 : ∀ ψ, Φ [] ψ = ψ := fun ψ => hext (by simp [hΦ])
    simp only [h0]
    exact ⟨fun y hy => ⟨hτ y hy, hfull y hy⟩, by simp⟩
  | cons q w ih =>
    obtain ⟨⟨p, i, v⟩, t⟩ := q
    obtain ⟨hfam, hbad⟩ := ih
    obtain ⟨ex, hex, -⟩ := exists_smooth_exponential (E := E) hι hinj
    have hfam' := fun y hy => forall_cocycle_velocity_pairMotion e hι hinj hu hΛ hΛa hΦ
      (hτ y hy) (hfull y hy) (((p, i, v), t) :: w)
    refine ⟨hfam', ?_⟩
    obtain ⟨Z, hZ, hiff⟩ := exists_null_forall_pairTwist_mem_iff e B hBc hB hsym hpos hcyc
      centralLocus_subset_minimal (isOpen_centralLocus_of_compact (E := E) π) hν hval hg hfin hsq
      hι hinj hu A p.2 hA hAinv
    obtain ⟨r, hr, hv⟩ := hval e
    -- null sets of classes are met for almost no parameter of a family with all velocities
    have hnull : ∀ σ : X → (π →* G),
        (∀ y ∈ V, (∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => σ q γ) y) ∧
          ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (σ y a) (u b)) →
            ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) y v) →
        μ (V ∩ (fun y => HomConj.mk (σ y)) ⁻¹' Z) = 0 := fun σ hσ =>
      measure_preimage_classes_eq_zero e B hBc hB hsym hpos hg hcyc hν hr hv μ hV
        (fun y hy => (hσ y hy).1) (fun y hy u hu => by
          obtain ⟨v, hv⟩ := (hσ y hy).2 u hu
          exact ⟨v, 0, fun γ => by simp [hv γ]⟩) hZ
    refine measure_mono_null (fun y hy => ?_) (measure_union_null hbad
      (measure_union_null (hnull _ hfam) (hnull _ hfam')))
    obtain ⟨hyV, hy⟩ := hy
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage, hyV, true_and, not_or,
      not_not] at hcon
    obtain ⟨hcon, hZ₁, hZ₂⟩ := hcon
    refine hy (Iff.trans ?_ hcon)
    -- the last twist, by the exponential of a vector fixed by the value of its curve
    set φ := Φ w (τ y)
    set x := genValues e φ
    let κ : G := ![x (.inl p.1.1), x (.inr p.1.1), x (.inl p.1.2), x (.inr p.1.2),
      (x (.inl p.1.2))⁻¹ * (x (.inr p.1.1))⁻¹ * x (.inl p.1.2) * x (.inr p.1.2)] i
    let f : G := ![1, 1, 1, 1, x (.inl p.1.2)] i
    let Y : E := chartAd 𝓘(ℝ, E) f (t • Λ (ι κ) v)
    have hY : chartAd 𝓘(ℝ, E) (f * κ * f⁻¹) Y = Y := by
      simp only [Y]
      rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel_right, chartAd_mul,
        ContinuousLinearMap.comp_apply, map_smul (chartAd 𝓘(ℝ, E) κ), hΛ]
    have hval' : ι ∘ genValues e (Φ (((p, i, v), t) :: w) (τ y)) =
        withPair p.1 (ι ∘ x) (twistBy i (ι (ex Y)) (pairValues p.1 (ι ∘ x))) := by
      rw [hΦ, List.foldr_cons, ← hΦ, hex, repDeriv_chartAd hι, map_smul]
      simp only [pairFlow, twistFlow]
      congr 3
      rw [show ι f⁻¹ = star (ι f) from (star_rep hu f).symm, mul_smul_comm, smul_mul_assoc]
      have hκ : curve i (pairValues p.1 (ι ∘ x)) = ι κ := by
        fin_cases i <;> simp [κ, curve, pairValues, star_rep hu]
      have hf : frame i (pairValues p.1 (ι ∘ x)) = ι f := by
        fin_cases i <;> simp [f, frame, pairValues]
      rw [hκ, hf]
    refine hiff φ _ Y (ex Y) (hex Y) hZ₁ hZ₂ ?_
    have hval'' : genValues e (Φ (((p, i, v), t) :: w) (τ y)) = _ := hinj.comp_left
      (hval'.trans (withPair_twistBy_comp ι (fun k => (star_rep hu k)) (fst_ne_snd p) x (ex Y) i))
    fin_cases i
    · exact .inl ⟨by simpa [f, κ] using hY, hval''⟩
    · exact .inr (.inl ⟨by simpa [f, κ] using hY, hval''⟩)
    · exact .inr (.inr (.inl ⟨by simpa [f, κ] using hY, hval''⟩))
    · exact .inr (.inr (.inr (.inl ⟨by simpa [f, κ] using hY, hval''⟩)))
    · refine .inr (.inr (.inr (.inr ⟨?_, hval''⟩)))
      convert hY using 3
      simp [f, κ, x]
      group

end Goldman.CompactErgodicity.Orbit
