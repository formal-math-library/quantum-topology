/-
The core of the closed surface on the stabiliser of the surface word.
-/
import Canon.Casson.Morita.Proofs.Core.Values
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerPart
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.SecondTrace

/-!
# The core of the closed surface

On the automorphisms trivial modulo the third term of the lower central series, `2 g + 1` times a
function of the core less `g - 1` times the trace of the contracted displacement is additive and
invariant.  On the twist of a block of `h` handles it is `12 h (g - h)`, and it vanishes on the
automorphisms that are inner on the closed surface.

## Main results

* `FiniteTypeFoundations.MoritaCore.closedCore_blockTwist`: the values.
* `FiniteTypeFoundations.MoritaCore.closedCore_eq_zero_of_realises`: the vanishing.
-/

open Matrix
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer genA genB)
open JohnsonKernel (Realises)

variable {g : ℕ}

/-- The core of the closed surface. -/
def closedCore (d : wordStabilizer g → ℚ) (α : wordStabilizer g) : ℚ :=
  (2 * g + 1) * d α - ((g : ℚ) - 1) * secondTrace α

variable {d : wordStabilizer g → ℚ}

/-- It is additive. -/
theorem closedCore_mul (hd : IsCoreFun 3 d) {α β : wordStabilizer g} (hα : α ∈ secondTrivial g)
    (hβ : β ∈ secondTrivial g) :
    closedCore d (α * β) = closedCore d α + closedCore d β := by
  simp only [closedCore, secondTrace_mul hα hβ,
    hd.apply_mul_of_trivial_right (crossed_of_mem_secondTrivial hβ).1
      (crossed_of_mem_secondTrivial hβ).2]
  push_cast
  ring

/-- **It is invariant under conjugation.** -/
theorem closedCore_conj (hd : IsCoreFun 3 d) {α : wordStabilizer g} (hα : α ∈ secondTrivial g)
    (q : wordStabilizer g) : closedCore d (q * α * q⁻¹) = closedCore d α := by
  simp only [closedCore, secondTrace_conj hα,
    hd.apply_conj_of_trivial (crossed_of_mem_secondTrivial hα).1
      (crossed_of_mem_secondTrivial hα).2]

/-- It is the function of the core up to a factor on what is trivial modulo the fourth term. -/
theorem closedCore_of_thirdTrivial (d : wordStabilizer g → ℚ) {α : wordStabilizer g}
    (hα : ∀ x, (α : Aut g) x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3) :
    closedCore d α = (2 * g + 1) * d α := by
  simp [closedCore, secondTrace_eq_zero hα]

variable (g) in
/-- The core of the closed surface as a homomorphism. -/
def closedHom (hd : IsCoreFun 3 d) : secondTrivial g →* Multiplicative ℚ :=
  MonoidHom.mk' (fun α => Multiplicative.ofAdd (closedCore d α)) fun α β => by
    rw [Subgroup.coe_mul, closedCore_mul hd α.2 β.2, ofAdd_add]

/-- The value at the inverse. -/
theorem closedCore_inv (hd : IsCoreFun 3 d) {α : wordStabilizer g} (hα : α ∈ secondTrivial g) :
    closedCore d α⁻¹ = -closedCore d α :=
  congrArg Multiplicative.toAdd (map_inv (closedHom g hd) ⟨α, hα⟩)

/-- The value at a power. -/
theorem closedCore_zpow (hd : IsCoreFun 3 d) {α : wordStabilizer g} (hα : α ∈ secondTrivial g)
    (m : ℤ) : closedCore d (α ^ m) = m * closedCore d α := by
  have h := congrArg Multiplicative.toAdd (map_zpow (closedHom g hd) ⟨α, hα⟩ m)
  simpa [closedHom, ← ofAdd_zsmul] using h

variable (hval : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1))

include hval

/-- **The values on the twists of the first handles.** -/
theorem closedCore_blockTwist {h : ℕ} (hh : 0 + h ≤ g) :
    closedCore d (blockTwist 0 h hh) = 12 * h * ((g : ℚ) - h) := by
  rw [closedCore, hval, secondTrace_blockTwist]
  push_cast
  ring

omit hval in
/-- The twist of the first handles in the other spelling. -/
theorem cast_handleTwist {h m : ℕ} (e : h + m = g) :
    (e ▸ handleTwist h m : wordStabilizer g) = blockTwist 0 h (by omega) := by
  subst e
  exact handleTwist_eq_blockTwist h m

omit hval in
/-- The conjugation by the surface word is the twist of all handles. -/
theorem relatorConj_eq_blockTwist : relatorConj g = blockTwist 0 g (zero_add g).le := by
  refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (relatorConj g : Aut g).toMonoidHom (blockTwistAut g 0 g).toMonoidHom
      fun a => ?_) x)
  show (relatorConj g : Aut g) (FreeGroup.of a) = blockTwistAut g 0 g (FreeGroup.of a)
  rw [blockTwistAut_of, blockImages, blockWord_self,
    if_pos ⟨Nat.zero_le _, by rcases a with j | j <;> simp [handle]⟩]
  rfl

/-- **The core of the closed surface vanishes on what is inner on the closed surface.** -/
theorem closedCore_eq_zero_of_realises (hg : 2 ≤ g) (hd : IsCoreFun 3 d) {θ : wordStabilizer g}
    (hθ : θ ∈ secondTrivial g) {w : FreeGroup (Fin g ⊕ Fin g)} (hw : Realises θ w) :
    closedCore d θ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  let Z : Subgroup (wordStabilizer (n + 2)) :=
    (closedHom (n + 2) hd).ker.map (secondTrivial (n + 2)).subtype
  have hZ : ∀ {a}, a ∈ Z ↔ a ∈ secondTrivial (n + 2) ∧ closedCore d a = 0 := fun {a} => by
    constructor
    · rintro ⟨⟨b, hb⟩, h0, rfl⟩
      exact ⟨hb, by simpa [closedHom, MonoidHom.mem_ker] using h0⟩
    · exact fun ⟨ha, h0⟩ => ⟨⟨a, ha⟩, by simp [closedHom, MonoidHom.mem_ker, h0], rfl⟩
  have : Z.Normal := ⟨fun a ha q => hZ.2 ⟨Subgroup.Normal.conj_mem inferInstance a (hZ.1 ha).1 q,
    by rw [closedCore_conj hd (hZ.1 ha).1, (hZ.1 ha).2]⟩⟩
  have hlast : ⁅genA (Fin.last (n + 1)), genB (Fin.last (n + 1))⁆ ∈
      JohnsonKernel.realisedWords Z := by
    have e : 1 + (n + 1) = n + 2 := by omega
    obtain ⟨β, hβ⟩ := JohnsonKernel.exists_realises_lastCommutator e
    refine ⟨_, hZ.2 ?_, hβ⟩
    rw [cast_handleTwist e, handleTwist_eq_blockTwist]
    have h1 := blockTwist_mem_secondTrivial (g := n + 2) (p := 0) (h := 1) (by omega)
    have h2 := blockTwist_mem_secondTrivial (g := n + 2) (p := 0) (h := n + 1) (by omega)
    have h3 := Subgroup.Normal.conj_mem inferInstance _ h1 β
    refine ⟨mul_mem (inv_mem h2) h3, ?_⟩
    rw [closedCore_mul hd (inv_mem h2) h3, closedCore_inv hd h2, closedCore_conj hd h1,
      closedCore_blockTwist hval, closedCore_blockTwist hval]
    push_cast
    ring
  obtain ⟨α, hα, hαw⟩ := JohnsonKernel.commutator_le_realisedWords_of_mem Z hlast
    (JohnsonKernel.mem_commutator_of_cl_eq_zero
      (JohnsonKernel.cl_eq_zero_of_realises hg hw hθ))
  have htriv : ∀ u, ((α⁻¹ * θ : wordStabilizer (n + 2)) : Aut (n + 2)) u * u⁻¹ ∈
      JohnsonKernel.wordClosure (n + 2) := fun u => by
    have h := JohnsonKernel.mk_apply_congr α⁻¹
      ((JohnsonKernel.realises_iff.1 hw u).trans (JohnsonKernel.realises_iff.1 hαw u).symm)
    rw [InvMemClass.coe_inv, MulAut.inv_apply_self] at h
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_inv_eq_one, Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
    exact h
  have hR : relatorConj (n + 2) ∈ Z := by
    rw [relatorConj_eq_blockTwist]
    exact hZ.2 ⟨blockTwist_mem_secondTrivial _, by rw [closedCore_blockTwist hval]; simp⟩
  have hmem := Subgroup.zpowers_le.2 hR
    (JohnsonKernel.mem_zpowers_relatorConj_of_trivial hg _ htriv)
  exact (hZ.1 (by simpa using mul_mem hα hmem)).2

end FiniteTypeFoundations.MoritaCore
