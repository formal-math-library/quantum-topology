/-
Convergence of framed local systems is that of the quotient of the framed representations.
-/
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Representation

/-!
# The topology of the moduli space of framed local systems

The moduli space of framed `PGL_m`-local systems on a punctured surface is the quotient of the space
of framed representations by `PGL_m`.  A sequence of complex framed local systems converges in the
sense of `FockGoncharov.FramedLocalSystem.IsLimit` exactly when the orbits of their framed
representations converge in the quotient topology.

## Main statement

* `ComparisonTheorems.FramedModuli.isLimit_iff`: the two notions of convergence agree.
-/

open CategoryTheory Filter Topology FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace ComparisonTheorems.FramedModuli

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)}
  {D : Discs P x₀}

/-- Elements of `PGL_m(ℂ)` and flags that converge have images that converge. -/
theorem tendsto_smul {α : Type*} {l : Filter α} {a : α → PGL(m, ℂ)} {b : PGL(m, ℂ)}
    {F : α → Flag ℂ m} {G : Flag ℂ m}
    (h : Tendsto (fun k => quotClass (a k)) l (𝓝 (quotClass b))) (h' : Tendsto F l (𝓝 G)) :
    Tendsto (fun k => a k • F k) l (𝓝 (b • G)) :=
  ((continuous_quotient_smul (m := m)).tendsto (quotClass b, G)).comp (h.prodMk_nhds h')

/-- The values and the flags of a framed representation. -/
def coords (r : FramedRep D m) :
    (FundamentalGroup ↥((P : Set M)ᶜ) x₀ → GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)) ×
      (P → Flag ℂ m) :=
  (fun γ => quotClass (r.hom γ), r.flag)

/-- Framed representations converge when their values and their flags do. -/
instance : TopologicalSpace (FramedRep D m) :=
  .induced coords inferInstance

/-- Framed representations converge exactly when their values at each loop and their flags
converge. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {s : α → FramedRep D m} {r : FramedRep D m} :
    Tendsto s l (𝓝 r) ↔
      (∀ γ, Tendsto (fun k => quotClass ((s k).hom γ)) l (𝓝 (quotClass (r.hom γ)))) ∧
        ∀ p, Tendsto (fun k => (s k).flag p) l (𝓝 (r.flag p)) := by
  rw [nhds_induced, tendsto_comap_iff, Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
  rfl

instance : ContinuousConstSMul PGL(m, ℂ) (FramedRep D m) where
  continuous_const_smul a := continuous_iff_continuousAt.2 fun r => by
    obtain ⟨h1, h2⟩ := tendsto_iff.1 (tendsto_id (α := FramedRep D m) (x := 𝓝 r))
    refine tendsto_iff.2 ⟨fun γ => ?_, fun p => ?_⟩
    · exact (tendsto_const_nhds.mul (h1 γ)).mul tendsto_const_nhds
    · exact tendsto_smul tendsto_const_nhds (h2 p)

instance [Countable (FundamentalGroup ↥((P : Set M)ᶜ) x₀)] :
    FirstCountableTopology (FramedRep D m) := by
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℂ))
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  have : FirstCountableTopology (GL (Fin m) ℂ) :=
    Units.isInducing_embedProduct.firstCountableTopology
  exact (IsInducing.induced coords).firstCountableTopology

variable [PathConnectedSpace ↥((P : Set M)ᶜ)] [Countable (FundamentalGroup ↥((P : Set M)ᶜ) x₀)]

/-- **Convergence of framed local systems is that of their moduli space**, the quotient of the space
of framed representations by `PGL_m(ℂ)`. -/
theorem isLimit_iff {Lseq : ℕ → FramedLocalSystem ℂ m P} {L : FramedLocalSystem ℂ m P}
    {s : ℕ → FramedRep D m} {r : FramedRep D m} (hs : ∀ k, IsRepOf (Lseq k) (s k))
    (hr : IsRepOf L r) :
    FramedLocalSystem.IsLimit Lseq L ↔
      Tendsto (fun k => (⟦s k⟧ : MulAction.orbitRel.Quotient PGL(m, ℂ) (FramedRep D m))) atTop
        (𝓝 ⟦r⟧) := by
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := PGL(m, ℂ)) (T := FramedRep D m)
  constructor
  · rintro ⟨L', hiso, htr, hfl⟩
    choose s' hs' using fun k => exists_isRepOf D (L' k)
    have horb : ∀ k, (⟦s k⟧ : MulAction.orbitRel.Quotient PGL(m, ℂ) (FramedRep D m)) = ⟦s' k⟧ :=
      fun k => by
        obtain ⟨a, ha⟩ := (isIsomorphic_iff (hs k) (hs' k)).1 (hiso k)
        exact (Quotient.sound ⟨a, ha⟩ : (⟦s' k⟧ : MulAction.orbitRel.Quotient _ _) = ⟦s k⟧).symm
    simp only [horb]
    refine (hq.continuous.tendsto r).comp (tendsto_iff.2 ⟨fun γ => ?_, fun p => ?_⟩)
    · refine Quotient.inductionOn γ fun γ => ?_
      have h := htr x₀ x₀ γ
      simp only [← (hs' _).1, ← hr.1]
      exact h
    · obtain ⟨U, hU, hflat, hlim⟩ := hfl p
      obtain ⟨W, hW, h⟩ := exists_nhds_flag_eq (m := m) D p hU
      have := D.neBot p
      obtain ⟨z, hz, hzW⟩ := ((hr.2 p).and (preimage_mem_comap
        (inter_mem hU (inter_mem hW (D.disc_mem p))))).exists
      obtain ⟨γ, hγ⟩ := D.joined p z hzW.2.2
      have e : ∀ k, (s' k).flag p =
          (transport (L' k).localSystem ((D.arc p).trans γ))⁻¹ • (L' k).flag p z := fun k => by
        rw [h (L' k) (s' k) (hs' k) (hflat k) z hzW.2.1 γ hγ, inv_smul_smul]
      have e' : r.flag p = (transport L.localSystem ((D.arc p).trans γ))⁻¹ • L.flag p z := by
        rw [hz γ hγ, inv_smul_smul]
      simp only [e, e']
      exact tendsto_smul (htr _ _ _).inv (hlim z hzW.1)
  · intro h
    obtain ⟨t, ht, hlim⟩ : ∃ t : ℕ → FramedRep D m, (∀ k, ∃ a : PGL(m, ℂ), a • s k = t k) ∧
        Tendsto t atTop (𝓝 r) := by
      classical
      obtain ⟨t, ht, hlim⟩ := LowerHemicontinuousAt.exists_seq_tendsto
        (isOpenMap_iff_lowerHemicontinuous.1 hq.isOpenMap ⟦r⟧) h (y₀ := r) rfl
      refine ⟨fun k => if ∃ a : PGL(m, ℂ), a • s k = t k then t k else s k, fun k => ?_,
        hlim.congr' (ht.mono fun k hk => ?_)⟩
      · beta_reduce
        split_ifs with hk
        · exact hk
        · exact ⟨1, one_smul _ _⟩
      · exact (if_pos (Quotient.exact hk : MulAction.orbitRel _ _ _ _)).symm
    obtain ⟨hhom, hflag⟩ := tendsto_iff.1 hlim
    let τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ) := fun x => transport L.localSystem (way x₀ x)
    have htr : ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), Tendsto
        (fun k => quotClass (transport (ofRep (t k) τ).localSystem γ)) atTop
          (𝓝 (quotClass (transport L.localSystem γ))) := fun x y γ => by
      have e : ∀ k, transport (ofRep (t k) τ).localSystem γ = _ := fun k =>
        transport_systemOf (t k).hom τ γ
      simp only [e]
      rw [transport_eq (x₀ := x₀) L γ, hr.1]
      exact (tendsto_const_nhds.mul (hhom _)).mul tendsto_const_nhds
    have htw : Tendsto (fun k => quotClass (twist (t k).hom τ)) atTop (𝓝 (quotClass 1)) := by
      have e : τ x₀ * (r.hom (FundamentalGroup.fromPath ⟦way x₀ x₀⟧))⁻¹ = 1 := by
        rw [← hr.1]
        exact mul_inv_cancel _
      rw [← e]
      exact (tendsto_const_nhds (x := quotClass (τ x₀))).mul (hhom _).inv
    refine ⟨fun k => ofRep (t k) τ, fun k => ?_, htr, fun p => ?_⟩
    · obtain ⟨a, ha⟩ := ht k
      exact (isIsomorphic_iff (hs k) (isRepOf_ofRep (t k) τ)).2 ⟨twist (t k).hom τ * a, by
        rw [mul_smul, ha]⟩
    · obtain ⟨V, hV, hVr⟩ := mem_comap.1 (hr.2 p)
      refine ⟨D.disc p ∩ V, inter_mem (D.disc_mem p) hV, fun k x y γ hγ => ?_, fun z hz => ?_⟩
      · obtain ⟨δ, hδ⟩ := D.joined p x (by simpa using (hγ 0).1)
        rw [flag_ofRep _ _ (trans_mem hδ fun t => (hγ t).1), flag_ofRep _ _ hδ]
        simp only [transport_trans, mul_smul]
      · obtain ⟨γ, hγ⟩ := D.joined p z hz.1
        rw [show L.flag p z = _ from hVr hz.2 γ hγ]
        simp only [flag_ofRep _ _ hγ]
        refine tendsto_smul (htr _ _ _) ?_
        rw [← one_smul PGL(m, ℂ) (r.flag p)]
        exact tendsto_smul htw (hflag p)

end ComparisonTheorems.FramedModuli
