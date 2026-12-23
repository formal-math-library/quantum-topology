/-
The cells of relabellings as mapping cylinders.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.ProductCell
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SideShift
import Canon.Other.Proofs.TQFT.Extended.Corresponds

/-!
# The cells of relabellings

A relabelling of Moore bordisms which fixes the points of both ends becomes, after normalisation,
an isomorphism of slabs, and the 2-cell of the relabelling goes to its mapping cylinder.

## Main results

* `Bridge.Bord2.exists_squareClass_ofRelabelling`,
  `Bridge.Bord2.exists_orientedSquareClass_ofRelabelling`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold MooreBordism

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- A relabelling read through a normaliser. -/
def relabelMap {X' Y' : BordismPoints ε} {N : MooreBordism X' Y'} (φ : M.Relabelling N) {r : ℝ}
    {E : ℝ → ℝ} (hE : IsNormaliser r E) :
    ℝ × BordismAmbient → ℝ × BordismAmbient :=
  hE.lineMap BordismAmbient ∘ φ.toFun ∘ (hE.lineMap BordismAmbient).symm

/-- After normalisation the 2-cell of a relabelling which fixes both ends is a product. -/
theorem exists_product_ofRelabelling (φ : M.Relabelling N)
    (hs : EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier) :
    ∃ (S : Canon.TwoBordism M N) (m r : ℝ) (E : ℝ → ℝ) (hE : IsNormaliser r E)
      (b : ℝ × BordismAmbient → ℝ × BordismAmbient) (f g : SurfaceAmbient → SurfaceAmbient),
      M.length + 1 ≤ r ∧ N.length + 1 ≤ r ∧ IsCurveIso M N m (relabelMap φ hE) b ∧
      TwoCell.mk S = (TwoCell.ofRelabelling φ hs ht).hom ∧
      IsSignedMap f (normalise M).toSubmanifold.cylinder (normaliseSurface S).toSubmanifold ∧
      IsSignedMap g (normaliseSurface S).toSubmanifold (normalise M).toSubmanifold.cylinder ∧
      LeftInvOn g f (normalise M).toSubmanifold.cylinder.carrier ∧
      LeftInvOn f g (normaliseSurface S).toSubmanifold.carrier ∧
      EqOn f id ((normalise M).toSubmanifold.cylinder.carrier ∩
        {q | q.1 < m ∨ q.2.1 < m ∨ 1 - m < q.2.1}) ∧
      EqOn f (Prod.map id (relabelMap φ hE)) ((normalise M).toSubmanifold.cylinder.carrier ∩
        {q | 1 - m < q.1}) := by
  obtain ⟨S, hS, hA⟩ := TwoCell.exists_rep_ofDiffeo φ.toDiffeo (TwoCell.exists_fix φ hs ht)
  obtain ⟨R₀, f, g, hf, hg, hgf, hfg, e₁, e₂⟩ := hA.exists_exact (R₁ := 0) (fun _ _ _ => rfl)
    fun p hp _ => φ.fst_toFun p hp
  obtain ⟨R₁, hR₁⟩ := exists_isBoxed S
  obtain ⟨R₂, hR₂⟩ := exists_isBoxed (Canon.TwoBordism.id M)
  set R := max R₀ (max R₁ R₂)
  have hbS : IsBoxed S R := hR₁.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hR₀ : R₀ ≤ R := le_max_left _ _
  have hR : (1 : ℝ) ≤ R := hbS.one_le
  obtain ⟨δ₀, hδ₀, hcol⟩ := φ.exists_collar
  obtain ⟨δ₁, hδ₁, hMX, hMY⟩ := M.exists_collar
  set δ := min (min δ₀ δ₁) 1
  have hδ : 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ 1 := ⟨lt_min (lt_min hδ₀ hδ₁) one_pos,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    min_le_right _ _⟩
  obtain ⟨E, hE⟩ := exists_isNormaliser (R + 1)
  have hlM : M.length + 1 ≤ R + 1 := by linarith [hbS.length_left]
  have hlN : N.length + 1 ≤ R + 1 := by linarith [hbS.length_right]
  set el := hE.lineMap BordismAmbient
  set e := hE.squareMap BordismAmbient
  set m := min (min (Real.sigmoid (-R)) (1 - Real.sigmoid R))
    (min (min (Real.sigmoid δ) (1 - Real.sigmoid (M.length - δ)))
      (min (slabWidth M) (slabWidth N)))
  have hm : 0 < m ∧ m ≤ Real.sigmoid (-R) ∧ m ≤ 1 - Real.sigmoid R ∧ m ≤ Real.sigmoid δ ∧
      m ≤ 1 - Real.sigmoid (M.length - δ) ∧ m ≤ slabWidth M ∧ m ≤ slabWidth N := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
        (lt_min (lt_min (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
          (lt_min (slabWidth_pos M) (slabWidth_pos N)))
    all_goals simp [m]
  have hlo : ∀ {τ s : ℝ}, s ∈ Icc (-(R + 1)) (R + 1) → m ≤ Real.sigmoid s → τ < m →
      hE.homeo.symm τ < s := fun hs h hτ => (hE.symm_lt_iff hs).2 (hτ.trans_le h)
  have hhi : ∀ {τ s : ℝ}, s ∈ Icc (-(R + 1)) (R + 1) → m ≤ 1 - Real.sigmoid s → 1 - m < τ →
      s < hE.homeo.symm τ := fun hs h hτ => (hE.lt_symm_iff hs).2 (by linarith)
  have hM' : (normalise M).toSubmanifold =
      M.toSubmanifold.transport el hE.contDiff_lineMap hE.contDiff_lineMap_symm :=
    normalise_eq M hE hlM
  have hN' : (normalise N).toSubmanifold =
      N.toSubmanifold.transport el hE.contDiff_lineMap hE.contDiff_lineMap_symm :=
    normalise_eq N hE hlN
  have hS' : (normaliseSurface S).toSubmanifold =
      S.toSubmanifold.transport e hE.contDiff_squareMap hE.contDiff_squareMap_symm :=
    normaliseSurface_eq hbS hE le_rfl
  have hA' : (normalise M).toSubmanifold.cylinder =
      M.toSubmanifold.cylinder.transport e hE.contDiff_squareMap hE.contDiff_squareMap_symm := by
    rw [hM']
    exact (hE.transport_squareMap_cylinder M.toSubmanifold).symm
  have hmem : ∀ {p}, p ∈ (normalise M).toSubmanifold.carrier →
      el.symm p ∈ M.toSubmanifold.carrier := fun hp => by
    rw [hM', mem_transport] at hp
    exact hp
  have hmemA : ∀ {q}, q ∈ (normalise M).toSubmanifold.cylinder.carrier →
      e.symm q ∈ M.toSubmanifold.cylinder.carrier := fun hq => by
    rw [hA', mem_transport] at hq
    exact hq
  refine ⟨S, m, R + 1, E, hE, el ∘ φ.invFun ∘ el.symm, e ∘ f ∘ e.symm, e ∘ g ∘ e.symm, hlM, hlN,
    ⟨?_, ?_, ?_, ?_, hm.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, ?_⟩, hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM', hN']
    exact φ.isSignedMap_toFun.conj el _ _
  · rw [hM', hN']
    exact φ.isSignedMap_invFun.conj el _ _
  · intro p hp
    simp [relabelMap, el, φ.left_inv (hmem hp)]
  · intro p hp
    rw [hN', mem_transport] at hp
    show el (φ.toFun (el.symm (el (φ.invFun (el.symm p))))) = p
    rw [el.symm_apply_apply, φ.right_inv hp]
    exact el.apply_symm_apply p
  · rintro p ⟨hp, hpm⟩
    suffices h : φ.toFun (el.symm p) = el.symm p by simp [relabelMap, el, h]
    have hp' := hmem hp
    rcases hpm with hpm | hpm
    · have ht' : (el.symm p).1 < δ :=
        hlo (s := δ) ⟨by linarith [hδ.1], by linarith [hδ.2.2.2]⟩ hm.2.2.2.1 hpm
      rw [(hcol _ hp').1 (ht'.trans_le hδ.2.1)]
      exact Prod.ext rfl (hs ((hMX _ ⟨ht'.trans_le hδ.2.2.1, trivial⟩).1.1 hp').2)
    · have ht' : M.length - δ < (el.symm p).1 :=
        hhi (s := M.length - δ) ⟨by linarith [hδ.2.2.2, M.length_nonneg],
          by linarith [hδ.1, hbS.length_left]⟩ hm.2.2.2.2.1 hpm
      rw [(hcol _ hp').2 (by linarith [hδ.2.1])]
      exact Prod.ext rfl (ht ((hMY _ ⟨show M.length - δ₁ < _ by linarith [hδ.2.2.1],
        trivial⟩).1.1 hp').2)
  · rw [hA', hS']
    exact hf.conj e _ _
  · rw [hA', hS']
    exact hg.conj e _ _
  · intro q hq
    simp [hgf (hmemA hq)]
  · intro q hq
    rw [hS', mem_transport] at hq
    simp [hfg hq]
  · rintro q ⟨hq, hq'⟩
    have h : e.symm q ∈ M.toSubmanifold.cylinder.carrier ∩
        {q | q.1 < -R₀ ∨ R₀ < |q.2.1|} := by
      refine ⟨hmemA hq, ?_⟩
      rcases hq' with h | h | h
      · have := hlo (s := -R) ⟨by linarith, by linarith⟩ hm.2.1 h
        exact Or.inl (show hE.homeo.symm q.1 < -R₀ by linarith)
      · have := hlo (s := -R) ⟨by linarith, by linarith⟩ hm.2.1 h
        exact Or.inr (lt_abs.2 (Or.inr (show R₀ < -hE.homeo.symm q.2.1 by linarith)))
      · have := hhi (s := R) ⟨by linarith, by linarith⟩ hm.2.2.1 h
        exact Or.inr (lt_abs.2 (Or.inl (show R₀ < hE.homeo.symm q.2.1 by linarith)))
    show e (f (e.symm q)) = q
    rw [e₁ h]
    exact e.apply_symm_apply q
  · rintro q ⟨hq, hq'⟩
    have h : e.symm q ∈ M.toSubmanifold.cylinder.carrier ∩
        {q | R₀ < q.1 ∨ R₀ < |q.2.1|} := by
      have := hhi (s := R) ⟨by linarith, by linarith⟩ hm.2.2.1 hq'
      exact ⟨hmemA hq, Or.inl (show R₀ < hE.homeo.symm q.1 by linarith)⟩
    show e (f (e.symm q)) = (q.1, el (φ.toFun (el.symm q.2)))
    rw [e₂ h]
    exact Prod.ext (hE.homeo.apply_symm_apply q.1) rfl

/-- The 2-cell of a relabelling which fixes both ends goes to the mapping cylinder of the
normalised relabelling. -/
theorem exists_squareClass_ofRelabelling (φ : M.Relabelling N)
    (hs : EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier) :
    ∃ (r : ℝ) (E : ℝ → ℝ) (hE : IsNormaliser r E)
      (ψ : Unoriented.BordismB.CollarDiffeo (slab M) (slab N)),
      M.length + 1 ≤ r ∧ N.length + 1 ≤ r ∧
      (∀ k : Slab M, slabVal (M := N) (ψ k) = relabelMap φ hE (slabVal k)) ∧
      squareClass (TwoCell.ofRelabelling φ hs ht).hom =
        Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ := by
  obtain ⟨S, m, r, E, hE, b, f, g, hlM, hlN, hab, hS, hf, hg, hgf, hfg, hfix, htop⟩ :=
    exists_product_ofRelabelling φ hs ht
  obtain ⟨ψ, hψ⟩ := exists_slabDiffeo hab
  exact ⟨r, E, hE, ψ, hlM, hlN, hψ,
    hS ▸ squareClass_eq_ofDiffeo ψ hψ hab.pos hf hg hgf hfg hfix htop⟩

/-- For signs in `ℤˣ` the 2-cell of a relabelling which fixes both ends goes to the mapping
cylinder of the normalised relabelling. -/
theorem exists_orientedSquareClass_ofRelabelling {X Y : BordismPoints ℤˣ}
    {M N : MooreBordism X Y} (φ : M.Relabelling N)
    (hs : EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier) :
    ∃ (r : ℝ) (E : ℝ → ℝ) (hE : IsNormaliser r E)
      (ψ : BordismB.CollarDiffeo (orientedSlab M) (orientedSlab N)),
      M.length + 1 ≤ r ∧ N.length + 1 ≤ r ∧
      (∀ k : Slab M, slabVal (M := N) (ψ k) = relabelMap φ hE (slabVal k)) ∧
      orientedSquareClass (TwoCell.ofRelabelling φ hs ht).hom =
        BordismB.TwoBordism.Class.ofDiffeo ψ := by
  obtain ⟨S, m, r, E, hE, b, f, g, hlM, hlN, hab, hS, hf, hg, hgf, hfg, hfix, htop⟩ :=
    exists_product_ofRelabelling φ hs ht
  obtain ⟨ψ, hψ⟩ := exists_orientedSlabDiffeo hab
  exact ⟨r, E, hE, ψ, hlM, hlN, hψ,
    hS ▸ orientedSquareClass_eq_ofDiffeo ψ hψ hab.pos hf hg hgf hfg hfix htop⟩

end Bridge.Bord2
