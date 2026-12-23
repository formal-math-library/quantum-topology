/-
The five twists of two neighbouring handles on the representations of a surface group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SurfaceGroupHom
import Canon.Goldman.Ergodicity.Proofs.Compact.TwistMotions

/-!
# The twists of two neighbouring handles

Let `a, b, c, d` be the values of the generators of the handles `i` and `j = i + 1`.  Besides
`aᵢ` and `aⱼ`, the curves `bᵢ`, `bⱼ` and `y = bᵢ⁻¹ aⱼ bⱼ aⱼ⁻¹` are, up to conjugation, first
generators of other identifications with the surface group: for `bᵢ` by
`[a, b] = [a b a⁻¹, a⁻¹]`, for `y` by `[a, b] [c, d] = [Z, y⁻¹] [y⁻¹ Q, d]` with `Q = a c d` and
`Z = Q c⁻¹`.  In these coordinates the twists `a ↦ a k` along `bᵢ` and
`(a, b, c) ↦ (a k, k⁻¹ b k, k⁻¹ c)` along `y` multiply a second generator by an element commuting
with its partner.  So each of the five keeps an invariant set of classes up to a null set.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_sewingCurve_equiv`: the coordinates of `y`.
* `Goldman.CompactErgodicity.Orbit.exists_null_forall_pairTwist_mem_iff`: invariance.
-/

open Function Filter MeasureTheory Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {g : ℕ}

/-- Tuples that differ on two neighbouring handles only, with the same product of their two
commutators, have the same product of all commutators. -/
theorem commutatorPrefix_eq_of_pair {Γ : Type*} [Group Γ] {a b a' b' : Fin g → Γ} {i j : Fin g}
    (hij : (j : ℕ) = i + 1) (ho : ∀ l, l ≠ i → l ≠ j → a' l = a l ∧ b' l = b l)
    (h : ⁅a' i, b' i⁆ * ⁅a' j, b' j⁆ = ⁅a i, b i⁆ * ⁅a j, b j⁆) :
    commutatorPrefix a' b' g = commutatorPrefix a b g := by
  have hpre : commutatorPrefix a' b' i = commutatorPrefix a b i := by
    rw [commutatorPrefix_congr (a := a) (b := b) (Nat.zero_le _) i.isLt.le fun l _ hl =>
      ho l (fun e => by simp [e] at hl) (fun e => by rw [e] at hl; omega)]
    simp
  have htwo : ∀ x y : Fin g → Γ, commutatorPrefix x y ((j : ℕ) + 1) =
      commutatorPrefix x y i * (⁅x i, y i⁆ * ⁅x j, y j⁆) := fun x y => by
    rw [commutatorPrefix_succ, hij, commutatorPrefix_succ, mul_assoc]
  rw [commutatorPrefix_congr (a := a) (b := b) (m := (j : ℕ) + 1) j.isLt le_rfl fun l hl _ =>
    ho l (fun e => by rw [e] at hl; omega) (fun e => by simp [e] at hl), htwo a' b', htwo a b,
    hpre, h]
  group

/-- A tuple that differs on one handle only, with the same commutator, has the same product of
all commutators. -/
theorem commutatorPrefix_eq_of_handle {Γ : Type*} [Group Γ] {a b a' b' : Fin g → Γ} {i : Fin g}
    (ho : ∀ l, l ≠ i → a' l = a l ∧ b' l = b l) (h : ⁅a' i, b' i⁆ = ⁅a i, b i⁆) :
    commutatorPrefix a' b' g = commutatorPrefix a b g := by
  simp only [commutatorPrefix_self]
  congr 2
  funext l
  rcases eq_or_ne l i with rfl | hl
  · exact h
  · rw [(ho l hl).1, (ho l hl).2]

variable {π : Type*} [Group π] (e : π ≃* SurfaceGroup g)

/-- **The coordinates of a second generator.**  An identification whose generators at `i` are
`a b a⁻¹` and `a⁻¹`, the others being those of `e`. -/
theorem exists_secondCurve_equiv (i : Fin g) :
    ∃ e' : π ≃* SurfaceGroup g,
      e'.symm (surfaceA g i) =
        e.symm (surfaceA g i) * e.symm (surfaceB g i) * (e.symm (surfaceA g i))⁻¹ ∧
      e'.symm (surfaceB g i) = (e.symm (surfaceA g i))⁻¹ ∧
      ∀ l, l ≠ i → e'.symm (surfaceA g l) = e.symm (surfaceA g l) ∧
        e'.symm (surfaceB g l) = e.symm (surfaceB g l) := by
  set A := surfaceA g
  set B := surfaceB g
  obtain ⟨f, hf⟩ := exists_hom_surfaceGroup (H := SurfaceGroup g)
    (update A i (A i * B i * (A i)⁻¹)) (update B i (A i)⁻¹) <| by
    rw [commutatorPrefix_eq_of_handle (a := A) (b := B) (i := i)
      (fun l hl => by simp [hl]) (by simp [commutatorElement_def]; group),
      commutatorPrefix_surface]
  obtain ⟨k, hk⟩ := exists_hom_surfaceGroup (H := SurfaceGroup g)
    (update A i (B i)⁻¹) (update B i (B i * A i * (B i)⁻¹)) <| by
    rw [commutatorPrefix_eq_of_handle (a := A) (b := B) (i := i)
      (fun l hl => by simp [hl]) (by simp [commutatorElement_def]; group),
      commutatorPrefix_surface]
  have hfA : ∀ l, f (A l) = _ := fun l => (hf l).1
  have hfB : ∀ l, f (B l) = _ := fun l => (hf l).2
  have hkA : ∀ l, k (A l) = _ := fun l => (hk l).1
  have hkB : ∀ l, k (B l) = _ := fun l => (hk l).2
  have hfk : f.comp k = MonoidHom.id _ :=
    surfaceGroup_hom_ext
      (fun l => by rcases eq_or_ne l i with rfl | hl <;> simp_all [A, B])
      (fun l => by
        rcases eq_or_ne l i with rfl | hl
        · simp_all [A, B]; group
        · simp_all [A, B])
  have hkf : k.comp f = MonoidHom.id _ :=
    surfaceGroup_hom_ext
      (fun l => by
        rcases eq_or_ne l i with rfl | hl
        · simp_all [A, B]; group
        · simp_all [A, B])
      (fun l => by rcases eq_or_ne l i with rfl | hl <;> simp_all [A, B])
  refine ⟨e.trans (MonoidHom.toMulEquiv k f hfk hkf), ?_, ?_, fun l hl => ?_⟩ <;>
    simp [*]

/-- **The coordinates of the curve through two handles.**  An identification whose generators at
`i` and `j` are `Z, y⁻¹` and `y⁻¹ Q, b j`, with `y = (b i)⁻¹ a j b j (a j)⁻¹`, `Q = a i a j b j`
and `Z = Q (a j)⁻¹`. -/
theorem exists_sewingCurve_equiv {i j : Fin g} (hij : (j : ℕ) = i + 1) :
    ∃ e' : π ≃* SurfaceGroup g,
      let a := e.symm (surfaceA g i)
      let b := e.symm (surfaceB g i)
      let c := e.symm (surfaceA g j)
      let d := e.symm (surfaceB g j)
      e'.symm (surfaceA g i) = a * c * d * c⁻¹ ∧
        e'.symm (surfaceB g i) = (b⁻¹ * (c * d * c⁻¹))⁻¹ ∧
        e'.symm (surfaceA g j) = (b⁻¹ * (c * d * c⁻¹))⁻¹ * (a * c * d) ∧
        e'.symm (surfaceB g j) = d ∧
        ∀ l, l ≠ i → l ≠ j → e'.symm (surfaceA g l) = e.symm (surfaceA g l) ∧
          e'.symm (surfaceB g l) = e.symm (surfaceB g l) := by
  have hne : j ≠ i := fun e => by rw [e] at hij; omega
  set A := surfaceA g
  set B := surfaceB g
  obtain ⟨f, hf⟩ := exists_hom_surfaceGroup (H := SurfaceGroup g)
    (update (update A i (A i * A j * B j * (A j)⁻¹)) j
      (((B i)⁻¹ * (A j * B j * (A j)⁻¹))⁻¹ * (A i * A j * B j)))
    (update B i ((B i)⁻¹ * (A j * B j * (A j)⁻¹))⁻¹) <| by
    rw [commutatorPrefix_eq_of_pair (a := A) (b := B) hij (fun l h₁ h₂ => by simp [h₁, h₂])
      (by simp [hne, hne.symm, commutatorElement_def]; group), commutatorPrefix_surface]
  obtain ⟨k, hk⟩ := exists_hom_surfaceGroup (H := SurfaceGroup g)
    (update (update A i ((B i)⁻¹ * A j * (B j)⁻¹ * (A j)⁻¹ * B i * A i)) j
      ((A i)⁻¹ * (B i)⁻¹ * A j))
    (update B i ((A i)⁻¹ * (B i)⁻¹ * A j * B j * (A j)⁻¹ * B i * A i * B i)) <| by
    rw [commutatorPrefix_eq_of_pair (a := A) (b := B) hij (fun l h₁ h₂ => by simp [h₁, h₂])
      (by simp [hne, hne.symm, commutatorElement_def]; group), commutatorPrefix_surface]
  have hfA : ∀ l, f (A l) = _ := fun l => (hf l).1
  have hfB : ∀ l, f (B l) = _ := fun l => (hf l).2
  have hkA : ∀ l, k (A l) = _ := fun l => (hk l).1
  have hkB : ∀ l, k (B l) = _ := fun l => (hk l).2
  have hfk : f.comp k = MonoidHom.id _ := surfaceGroup_hom_ext
    (fun l => by
      rcases eq_or_ne l i with rfl | h₁
      · simp [hfA, hfB, hkA, hne, hne.symm, A, B]; group
      rcases eq_or_ne l j with rfl | h₂
      · simp [hfA, hfB, hkA, hne.symm, A, B]; group
      · simp [hfA, hkA, h₁, h₂, A])
    (fun l => by
      rcases eq_or_ne l i with rfl | h₁
      · simp [hfA, hfB, hkB, hne, hne.symm, A, B]; group
      · simp [hfB, hkB, h₁, B])
  have hkf : k.comp f = MonoidHom.id _ := surfaceGroup_hom_ext
    (fun l => by
      rcases eq_or_ne l i with rfl | h₁
      · simp [hkA, hkB, hfA, hne, hne.symm, A, B]; group
      rcases eq_or_ne l j with rfl | h₂
      · simp [hkA, hkB, hfA, hne, hne.symm, A, B]; group
      · simp [hkA, hfA, h₁, h₂, A])
    (fun l => by
      rcases eq_or_ne l i with rfl | h₁
      · simp [hkA, hkB, hfB, hne, A, B]; group
      · simp [hkB, hfB, h₁, B])
  refine ⟨e.trans (MonoidHom.toMulEquiv k f hfk hkf), ?_, ?_, ?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [hne.symm, *]

end Goldman.CompactErgodicity.Orbit

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
  (hUo : IsOpen[homTopology π G] U)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν)
  (hval : ∀ e : π ≃* SurfaceGroup g, ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  (hg : 2 ≤ g) (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ) (A : Set (HomConj π G))

include hBc hB hsym hpos hcyc hUW hUo hν hval hg hfin hsq hι hinj hu in
/-- **Twists along a second generator.**  Outside a null set, multiplying the value `a` of `aᵢ` by
the exponential of a vector fixed by that of `bᵢ` does not change membership in an invariant
set. -/
theorem exists_null_forall_secondTwist_mem_iff (i : Fin g) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    MeasurableSet A → (∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A =ᵐ[ν] A) →
      ∃ Z : Set (HomConj π G), ν Z = 0 ∧ ∀ (φ ψ : π →* G) (X : E) (k : G),
        chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) X = X →
        ι k = NormedSpace.exp (repDeriv ι X) →
        genValues e ψ = update (genValues e φ) (.inl i) (genValues e φ (.inl i) * k) →
        HomConj.mk φ ∉ Z → HomConj.mk ψ ∉ Z → (HomConj.mk ψ ∈ A ↔ HomConj.mk φ ∈ A) := by
  intro hA hAinv
  obtain ⟨ex, hex, -, hex0, hexeq, hexadd, hcomm, -⟩ :=
    exists_smooth_exponential (E := E) hι hinj
  obtain ⟨e', hA', hB', ho⟩ := exists_secondCurve_equiv e i
  obtain ⟨r, hr, hv⟩ := hval e'
  obtain ⟨Z, hZ, hiff⟩ := exists_null_forall_twist_mem_iff e' B hBc hB hsym hpos hcyc hUW hUo hν hr
    hv hg hfin hsq hι hinj hu i A hA hAinv
  refine ⟨Z, hZ, fun φ ψ X k hX hk hψ hφZ hψZ => ?_⟩
  obtain rfl : k = ex X := hinj (hk.trans (hex X).symm)
  set a := genValues e φ (.inl i)
  set b := genValues e φ (.inr i)
  have hval' : ∀ (χ : π →* G) (l : Fin g),
      genValues e' χ (.inl l) = χ (e'.symm (surfaceA g l)) ∧
      genValues e' χ (.inr l) = χ (e'.symm (surfaceB g l)) ∧
      χ (e.symm (surfaceA g l)) = genValues e χ (.inl l) ∧
      χ (e.symm (surfaceB g l)) = genValues e χ (.inr l) := fun χ l => ⟨rfl, rfl, rfl, rfl⟩
  have ha : genValues e' φ (.inl i) = a * b * a⁻¹ := by
    simp [(hval' φ i).1, hA', (hval' φ i).2.2, a, b]
  have hinv : (ex X)⁻¹ = ex (-X) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h := hexadd 1 (-1) X
    rw [add_neg_cancel, zero_smul, hex0, one_smul, neg_one_smul] at h
    exact h.symm
  refine hiff φ ψ (chartAd 𝓘(ℝ, E) a (-X)) (a * (ex X)⁻¹ * a⁻¹) ?_ ?_ ?_ hφZ hψZ
  · rw [ha, ← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel_right, chartAd_mul,
      ContinuousLinearMap.comp_apply, map_neg, map_neg, map_neg, hX]
  · rw [← hex, hexeq, hinv]
  · have hb : Commute b (ex X) := hcomm b X hX
    funext s
    rcases s with l | l <;> rcases eq_or_ne l i with rfl | hl
    · rw [update_of_ne Sum.inl_ne_inr]
      simp only [(hval' ψ l).1, (hval' φ l).1, hA', map_mul, map_inv, (hval' ψ l).2.2,
        (hval' φ l).2.2, hψ, update_self, update_of_ne Sum.inr_ne_inl]
      rw [mul_assoc (genValues e φ (.inl l)), ← hb.eq]
      group
      simp [a, b, mul_assoc]
    · rw [update_of_ne Sum.inl_ne_inr]
      simp [(hval' ψ l).1, (hval' φ l).1, (ho l hl).1, (hval' ψ l).2.2, (hval' φ l).2.2, hψ, hl]
    · rw [update_self]
      simp only [(hval' ψ l).2.1, (hval' φ l).2.1, hB', map_inv, (hval' ψ l).2.2, (hval' φ l).2.2,
        hψ, update_self, a]
      group
    · rw [update_of_ne (by simpa using hl)]
      simp [(hval' ψ l).2.1, (hval' φ l).2.1, (ho l hl).2, (hval' ψ l).2.2, (hval' φ l).2.2, hψ]

include hBc hB hsym hpos hcyc hUW hUo hν hval hg hfin hsq hι hinj hu in
/-- **The five twists of two neighbouring handles.**  Outside one null set none of them, by the
exponential of a vector fixed by the value of its curve, changes membership in an invariant
set. -/
theorem exists_null_forall_pairTwist_mem_iff {i j : Fin g} (hij : (j : ℕ) = i + 1) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    MeasurableSet A → (∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A =ᵐ[ν] A) →
      ∃ Z : Set (HomConj π G), ν Z = 0 ∧ ∀ (φ ψ : π →* G) (X : E) (k : G),
        ι k = NormedSpace.exp (repDeriv ι X) →
        HomConj.mk φ ∉ Z → HomConj.mk ψ ∉ Z →
        let v := genValues e φ
        let a := v (.inl i)
        let b := v (.inr i)
        let c := v (.inl j)
        let d := v (.inr j)
        let w := genValues e ψ
        (chartAd 𝓘(ℝ, E) a X = X ∧ w = update v (.inr i) (b * k) ∨
          chartAd 𝓘(ℝ, E) b X = X ∧ w = update v (.inl i) (a * k) ∨
          chartAd 𝓘(ℝ, E) c X = X ∧ w = update v (.inr j) (d * k) ∨
          chartAd 𝓘(ℝ, E) d X = X ∧ w = update v (.inl j) (c * k) ∨
          chartAd 𝓘(ℝ, E) (b⁻¹ * (c * d * c⁻¹)) X = X ∧
            w = update (update (update v (.inl i) (a * k)) (.inr i) (k⁻¹ * b * k)) (.inl j)
              (k⁻¹ * c)) →
        (HomConj.mk ψ ∈ A ↔ HomConj.mk φ ∈ A) := by
  intro hA hAinv
  have hne : j ≠ i := fun e => by rw [e] at hij; omega
  obtain ⟨ex, hex, -, -, -, -, hcomm, -⟩ := exists_smooth_exponential (E := E) hι hinj
  obtain ⟨e', hAi, hBi, hAj, hBj, ho⟩ := exists_sewingCurve_equiv e hij
  obtain ⟨r, hr, hv⟩ := hval e
  obtain ⟨Za, hZa, ha⟩ := exists_null_forall_twist_mem_iff e B hBc hB hsym hpos hcyc hUW hUo hν hr
    hv hg hfin hsq hι hinj hu i A hA hAinv
  obtain ⟨Zc, hZc, hc⟩ := exists_null_forall_twist_mem_iff e B hBc hB hsym hpos hcyc hUW hUo hν hr
    hv hg hfin hsq hι hinj hu j A hA hAinv
  obtain ⟨Zb, hZb, hb⟩ := exists_null_forall_secondTwist_mem_iff e B hBc hB hsym hpos hcyc hUW
    hUo hν hval hg hfin hsq hι hinj hu A i hA hAinv
  obtain ⟨Zd, hZd, hd⟩ := exists_null_forall_secondTwist_mem_iff e B hBc hB hsym hpos hcyc hUW
    hUo hν hval hg hfin hsq hι hinj hu A j hA hAinv
  obtain ⟨Zy, hZy, hy⟩ := exists_null_forall_secondTwist_mem_iff e' B hBc hB hsym hpos hcyc hUW
    hUo hν hval hg hfin hsq hι hinj hu A i hA hAinv
  refine ⟨Za ∪ Zb ∪ Zc ∪ Zd ∪ Zy, by simp [hZa, hZb, hZc, hZd, hZy],
    fun φ ψ X k hk hφ hψ => ?_⟩
  intro v a b c d w h
  simp only [mem_union, not_or] at hφ hψ
  rcases h with h | h | h | h | ⟨hX, hw⟩
  · exact ha φ ψ X k h.1 hk h.2 hφ.1.1.1.1 hψ.1.1.1.1
  · exact hb φ ψ X k h.1 hk h.2 hφ.1.1.1.2 hψ.1.1.1.2
  · exact hc φ ψ X k h.1 hk h.2 hφ.1.1.2 hψ.1.1.2
  · exact hd φ ψ X k h.1 hk h.2 hφ.1.2 hψ.1.2
  have hval' : ∀ (χ : π →* G) (l : Fin g),
      genValues e' χ (.inl l) = χ (e'.symm (surfaceA g l)) ∧
      genValues e' χ (.inr l) = χ (e'.symm (surfaceB g l)) ∧
      χ (e.symm (surfaceA g l)) = genValues e χ (.inl l) ∧
      χ (e.symm (surfaceB g l)) = genValues e χ (.inr l) := fun χ l => ⟨rfl, rfl, rfl, rfl⟩
  have hyk : Commute (b⁻¹ * (c * d * c⁻¹)) k := by
    rw [show k = ex X from hinj (hk.trans (hex X).symm)]
    exact hcomm _ X hX
  have hwv : ∀ l, l ≠ i → l ≠ j → w (.inl l) = v (.inl l) ∧ w (.inr l) = v (.inr l) :=
    fun l h₁ h₂ => by simp [hw, h₁, h₂]
  have hwi : w (.inl i) = a * k ∧ w (.inr i) = k⁻¹ * b * k ∧ w (.inl j) = k⁻¹ * c ∧
      w (.inr j) = d := by
    simp [hw, hne, hne.symm, d]
  have hy' : (k⁻¹ * b * k)⁻¹ * (k⁻¹ * c * d * (k⁻¹ * c)⁻¹) = b⁻¹ * (c * d * c⁻¹) := by
    have h₁ : (k⁻¹ * b * k)⁻¹ * (k⁻¹ * c * d * (k⁻¹ * c)⁻¹) =
        k⁻¹ * ((b⁻¹ * (c * d * c⁻¹)) * k) := by group
    rw [h₁, hyk.eq, inv_mul_cancel_left]
  refine hy φ ψ X k ?_ hk (funext fun s => ?_) hφ.2 hψ.2
  · have h₁ : genValues e' φ (.inr i) = (b⁻¹ * (c * d * c⁻¹))⁻¹ := by
      simp [(hval' φ i).2.1, hBi, (hval' φ i).2.2, (hval' φ j).2.2, b, c, d, v]
    rw [h₁]
    conv_lhs => rw [← hX, ← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel,
      chartAd_one, ContinuousLinearMap.id_apply]
  rcases s with l | l <;> rcases eq_or_ne l i with rfl | h₁
  · simp only [update_self, (hval' ψ l).1, (hval' φ l).1, hAi, map_mul, map_inv,
      (hval' ψ l).2.2, (hval' φ l).2.2, (hval' ψ j).2.2, (hval' φ j).2.2, v, w, a, c, d] at hwi ⊢
    rw [hwi.1, hwi.2.2.1, hwi.2.2.2]
    group
  · rw [update_of_ne (by simpa using h₁)]
    rcases eq_or_ne l j with rfl | h₂
    · simp only [(hval' ψ l).1, (hval' φ l).1, hAj, map_mul, map_inv, (hval' ψ i).2.2,
        (hval' φ i).2.2, (hval' ψ l).2.2, (hval' φ l).2.2]
      change (w (.inr i))⁻¹ * (w (.inl l) * w (.inr l) * (w (.inl l))⁻¹) |> fun y =>
        y⁻¹ * (w (.inl i) * w (.inl l) * w (.inr l)) = _
      rw [hwi.1, hwi.2.1, hwi.2.2.1, hwi.2.2.2, hy']
      group
      rfl
    · simp [(hval' ψ l).1, (hval' φ l).1, (ho l h₁ h₂).1, (hval' ψ l).2.2, (hval' φ l).2.2,
        (hwv l h₁ h₂).1, w, v]
  · rw [update_of_ne Sum.inr_ne_inl]
    simp only [(hval' ψ l).2.1, (hval' φ l).2.1, hBi, map_mul, map_inv, (hval' ψ l).2.2,
      (hval' φ l).2.2, (hval' ψ j).2.2, (hval' φ j).2.2]
    change ((w (.inr l))⁻¹ * (w (.inl j) * w (.inr j) * (w (.inl j))⁻¹))⁻¹ = _
    rw [hwi.2.1, hwi.2.2.1, hwi.2.2.2, hy']
  · rw [update_of_ne Sum.inr_ne_inl]
    rcases eq_or_ne l j with rfl | h₂
    · simp only [(hval' ψ l).2.1, (hval' φ l).2.1, hBj, (hval' ψ l).2.2, (hval' φ l).2.2]
      exact hwi.2.2.2
    · simp only [(hval' ψ l).2.1, (hval' φ l).2.1, (ho l h₁ h₂).2, (hval' ψ l).2.2,
        (hval' φ l).2.2]
      exact (hwv l h₁ h₂).2

end Goldman.CompactErgodicity.Orbit
