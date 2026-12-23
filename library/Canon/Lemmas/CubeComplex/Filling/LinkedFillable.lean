/-
Some filling below any threshold of a cubulated group is cubulated.
-/
import Canon.Lemmas.CubeComplex.Filling.LinkedCubulation
import Canon.Lemmas.CubeComplex.Filling.LinkedPrepare
import Canon.Lemmas.GroupTheory.DehnFilling.CoreFamily
import Canon.Lemmas.GroupTheory.DehnFilling.EquivariantFamily

/-!
# Deep parity fillings

A word-hyperbolic group acts properly and cofinitely on a halfspace system and has an almost
malnormal family of quasiconvex subgroups with separable quasiconvex subgroups. Below any
equivariant family of subgroups of finite index there is one with large translation on the cores;
the parity subgroups of linking groups below it generate a filling that is again cubulated.

## Main results

* `CubeComplex.HalfspaceSystem.exists_fillingFamily_le_dist`: families with large translation.
* `CubeComplex.Agol.exists_filling_hasProperCofiniteSystem`: the cubulated filling.
-/

open MulAction DehnFilling

universe u

namespace CubeComplex.HalfspaceSystem

variable {G V P α : Type*} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]
  {X : HalfspaceSystem V P}

/-- With residually finite stabilisers, below an equivariant family of subgroups of finite index
there is one moving every point of every core far. -/
theorem exists_fillingFamily_le_dist [Nonempty V] [Finite (orbitRel.Quotient G α)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {C : α → Set V}
    (hC : ∀ (g : G) a, ∀ v ∈ C a, g • v ∈ C (g • a))
    (hCF : ∀ a, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C a, ∃ g ∈ stabilizer G a, g • v ∈ F)
    (hres : ∀ a : α, Group.ResiduallyFinite (stabilizer G a)) {F : α → Subgroup G}
    (hF : IsFillingFamily G F) (L : ℕ) :
    ∃ D : α → Subgroup G, IsFillingFamily G D ∧ (∀ a, D a ≤ F a) ∧
      ∀ a, ∀ h ∈ D a, h ≠ 1 → ∀ v ∈ C a, L ≤ X.graph.dist v (h • v) := by
  classical
  choose E hE hE' using hCF
  let r : orbitRel.Quotient G α → α := fun o => o.out
  have hbad : ∀ o, {h : G | h ≠ 1 ∧ ∃ f ∈ E (r o), X.graph.dist f (h • f) ≤ L}.Finite := fun o =>
    ((hE (r o)).biUnion fun f _ => finite_setOf_dist_smul_le hnext hstab f L).subset
      fun h ⟨_, f, hf, hd⟩ => Set.mem_biUnion hf hd
  choose Q hQ hQ' using fun o =>
    have := hres (r o)
    exists_finiteIndex_avoiding (r o) (hbad o).toFinset
      (fun h => ((hbad o).mem_toFinset.1 h).1 rfl)
  obtain ⟨D, hle, hconj, hrel, hD⟩ := DehnFilling.exists_equivariant_family r
    (fun o => Q o ⊓ stabilizer G (r o) ⊓ F (r o)) fun o =>
      Subgroup.relIndex_inf_ne_zero (by rw [Subgroup.inf_relIndex_right]; exact hQ o)
        (hF.relIndex_ne_zero _)
  have hrep : ∀ a, ∃ (o : orbitRel.Quotient G α) (g : G), g • a = r o := fun a =>
    ⟨⟦a⟧, orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G α) a)⟩
  refine ⟨D, ⟨hle, hconj, hrel⟩, fun a x hx => ?_, fun a h hh hne v hv => not_lt.1 fun hlt => ?_⟩
  · obtain ⟨o, g, hg⟩ := hrep a
    have h1 := hF.conj_mem g⁻¹ _ _ (hD o (hg ▸ hconj g a x hx)).2
    rw [← hg, inv_smul_smul, inv_inv] at h1
    simpa [mul_assoc] using h1
  · obtain ⟨o, g, hg⟩ := hrep a
    obtain ⟨s, hs, hsv⟩ := hE' (r o) (g • v) (hg ▸ hC g a v hv)
    have hsg : (s * g) • a = r o := by rw [mul_smul, hg, mem_stabilizer_iff.1 hs]
    have hmem := hD o (hsg ▸ hconj (s * g) a h hh)
    refine hQ' o _ ((hbad o).mem_toFinset.2 ⟨fun e => hne (conj_eq_one_iff.1 e), _, hsv, ?_⟩)
      hmem.1
    rw [← mul_smul s g v, ← mul_smul, inv_mul_cancel_right, mul_smul (s * g) h v,
      dist_smul hstep]
    exact hlt.le

end CubeComplex.HalfspaceSystem

namespace CubeComplex.Agol

open HalfspaceSystem

/-- **Cubulated fillings.** Below any threshold some filling family has a cubulated quotient. -/
theorem exists_filling_hasProperCofiniteSystem {H : Type u} [Group H] {α : Type u} [MulAction H α]
    [Finite (orbitRel.Quotient H α)] (hH : Group.IsWordHyperbolic H)
    (hsys : HasProperCofiniteSystem H)
    (hqc : ∀ T : Set H, T.Finite → Subgroup.closure T = ⊤ →
      ∀ a : α, (stabilizer H a).IsQuasiconvex T)
    (hmal : ∀ a b : α, a ≠ b → ((stabilizer H a ⊓ stabilizer H b : Subgroup H) : Set H).Finite)
    (hgood : ∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizer H a))
    (F : α → Subgroup H) (hF : IsFillingFamily H F) :
    ∃ N : α → Subgroup H, IsFillingFamily H N ∧ (∀ a, N a ≤ F a) ∧
      ∀ (K : Subgroup H) [K.Normal], K = ⨆ a, N a → Group.IsWordHyperbolic (H ⧸ K) →
        HasProperCofiniteSystem (H ⧸ K) := by
  obtain ⟨V, P, _, _, X, hstep, hne, hfin, hnext, hstab, hused⟩ := hsys
  obtain ⟨T, hT, hTg, -⟩ := id hH
  obtain ⟨C, δ, B, hP, hC, hCF, -⟩ :=
    exists_cores hstep hH hnext hstab hused hT hTg (hqc T hT hTg) hmal
  have hhyp : ∀ a : α, Group.IsWordHyperbolic (stabilizer H a) := fun a =>
    (hqc T hT hTg a).isWordHyperbolic hH hTg hT
  obtain ⟨b, hb⟩ := exists_ncard_hyperplanes_near_le hstep hnext (40 * (δ + B + 1))
  obtain ⟨D, hD, hDF, hdeep⟩ := exists_fillingFamily_le_dist hstep hnext hstab hC hCF
    (fun a => (hgood a).residuallyFinite (hhyp a)) hF (400 * (δ + B + 1) + 12 * δ + 5)
  obtain ⟨U, hle, hUD, hconj, hrel, hfar, hkconj, hkrel, hdet⟩ :=
    exists_parity_family hstep hC hP.convex hP.nonempty hCF hhyp hgood hnext hstab hb
      (1000 * (δ + B + 1) + 2 * (40 * (δ + B + 1) + 2 * b) + 1) hD.relIndex_ne_zero hD.conj_mem
  have hkD : ∀ a, X.parityKernel (U a) ≤ D a := fun a => (parityKernel_le _).trans (hUD a)
  refine ⟨fun a => X.parityKernel (U a),
    ⟨fun a => (parityKernel_le _).trans (hle a), hkconj, hkrel⟩,
    fun a => (hkD a).trans (hDF a), fun K _ hK _ => ?_⟩
  have hL : X.IsLinking C U (1000 * (δ + B + 1) + 2 * (40 * (δ + B + 1) + 2 * b) + 1) :=
    ⟨hstep, hC, hle, hconj, fun a p hp g hg => hfar a g hg p hp⟩
  exact hL.hasProperCofiniteSystem_quotient hP (fun _ => le_rfl) hK hnext hstab hCF hkconj hkrel
    (fun a h hh hne => hdeep a h (hkD a hh) hne) le_rfl le_rfl (by omega) (by omega) hdet

end CubeComplex.Agol
