/-
Relabellings of composites and gluings of slabs.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Functor
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelSlab

/-!
# Concatenated relabellings through seams

A seam can be chosen for two pairs of Moore bordisms of the same lengths at once, so narrow that
two relabellings are constant in time across it.  Through it the map of slabs of the concatenated
relabelling is the map glued from the maps of the pieces, so the comparisons of composites with
gluings carry the square of the one to the glued square of the others.

## Main results

* `Bridge.Bord2.exists_seam_relabelSlab_hcomp`: the map of slabs on the two pieces.
* `Bridge.Bord2.cell_relabelSlab_hcomp`: the 2-morphism of the square of a concatenation.
-/

open Set Filter Topology Manifold CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold MooreBordism BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

section Seam

variable {ε : Type} [InvolutiveNeg ε] {X Y Z X' Y' Z' : BordismPoints ε} {A : MooreBordism X Y}
  {B : MooreBordism Y Z} {A' : MooreBordism X' Y'} {B' : MooreBordism Y' Z'}

/-- A common narrow seam of two composites of the same lengths. -/
theorem exists_isStandardSeam_pair (hA : A'.length = A.length) (hB : B'.length = B.length)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a b : ℝ → ℝ) (r η w : ℝ) (E : ℝ → ℝ) (hE : IsNormaliser r E),
      IsSeamPair hE A.length w a b ∧ A.length + B.length + 2 ≤ r ∧ 0 < η ∧ η ≤ δ ∧ η ≤ 1 ∧
      (∀ x ≤ Real.sigmoid (A.length - η), a x = x) ∧
      (∀ s ∈ Icc η (B.length + 1), b (Real.sigmoid s) = Real.sigmoid (s + A.length)) ∧
      IsStandardSeam A B a b ∧ IsStandardSeam A' B' a b := by
  obtain ⟨η₁, hη₁, hη₁', hM₁, hN₁, hK₁⟩ := exists_seamWidth A B
  obtain ⟨η₂, hη₂, -, hM₂, hN₂, hK₂⟩ := exists_seamWidth A' B'
  set η := min δ (min η₁ η₂)
  have hle : η ≤ δ ∧ η ≤ η₁ ∧ η ≤ η₂ := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hη : 0 < η := lt_min hδ (lt_min hη₁ hη₂)
  have hη' : η ≤ 1 / 2 := hle.2.1.trans hη₁'
  have hL := A.length_nonneg
  have hL' := B.length_nonneg
  obtain ⟨r, E, α, β, C, hE, hr, -, -, w, hw, hspec⟩ :=
    exists_isSeamPair 0 A.length (R := B.length + 1) (half_pos hη) (by linarith)
  obtain ⟨hp, -, hfix, hshift⟩ := hspec A.length (abs_of_nonneg hL).le
  rw [abs_of_nonneg hL, abs_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ B.length + 1)] at hr
  refine ⟨_, _, r, η / 2, w, E, hE, hp, by linarith, half_pos hη, by linarith [hle.1],
    by linarith, hfix, fun s hs => by simpa using hshift s ⟨by linarith [hs.1], hs.2⟩, ?_, ?_⟩
  · exact isStandardSeam_of_seamPair hp (by linarith) hη hη'
      (hM₁.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1, hle.2.1]), trivial⟩)
      (hN₁.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.2.1, trivial⟩)
      (hK₁.mono fun q hq => ⟨⟨by linarith [hq.1.1, hle.2.1], by linarith [hq.1.2, hle.2.1]⟩,
        trivial⟩) hfix fun s hs => by simpa using hshift s ⟨by linarith [hs.1], hs.2⟩
  · refine isStandardSeam_of_seamPair (M := A') (N := B') (η := η) (by rw [hA]; exact hp)
      (by linarith) hη hη'
      (hM₂.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1, hle.2.2]), trivial⟩)
      (hN₂.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.2.2, trivial⟩)
      (hK₂.mono fun q hq => ⟨⟨by linarith [hq.1.1, hle.2.2], by linarith [hq.1.2, hle.2.2]⟩,
        trivial⟩) (fun x hx => hfix x (by rwa [hA] at hx)) fun s hs => ?_
    rw [hA]
    simpa using hshift s ⟨by linarith [hs.1], by rw [← hB]; exact hs.2⟩

variable (φ : A.Relabelling A') (ψ : B.Relabelling B')
  (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)

/-- Through a common narrow seam, the map of slabs of a concatenated relabelling is given by the
maps of the pieces. -/
theorem exists_seam_relabelSlab_hcomp :
    ∃ (a b : ℝ → ℝ) (hS : IsStandardSeam A B a b) (hS' : IsStandardSeam A' B' a b),
      (∀ z, relabelSlab (φ.hcomp ψ h) (hS.left.map z) = hS'.left.map (relabelSlab φ z)) ∧
        ∀ z, relabelSlab (φ.hcomp ψ h) (hS.right.map z) = hS'.right.map (relabelSlab ψ z) := by
  obtain ⟨-, η₀, hη₀, hspec⟩ := Relabelling.hcompFun_spec φ ψ h
  obtain ⟨δ₁, hδ₁, hcolA⟩ := φ.exists_collar
  obtain ⟨δ₂, hδ₂, hcolB⟩ := ψ.exists_collar
  obtain ⟨a, b, r, η, w, E, hE, hp, hr, hη, hηδ, hη1, hfix, hshift, hS, hS'⟩ :=
    exists_isStandardSeam_pair (A := A) (B := B) φ.length_eq.symm ψ.length_eq.symm
      (lt_min hη₀ (lt_min hδ₁ hδ₂))
  have hle : η ≤ η₀ ∧ η ≤ δ₁ ∧ η ≤ δ₂ := ⟨hηδ.trans (min_le_left _ _),
    hηδ.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hL := A.length_nonneg
  have hL' := B.length_nonneg
  have hLen : (A.comp B).length = A.length + B.length := rfl
  have hrK : (A.comp B).length + 1 ≤ r := by rw [hLen]; linarith
  have hs0 : Real.sigmoid A.length = E A.length :=
    (hE.eq_sigmoid _ ⟨by linarith, by linarith⟩).symm
  obtain ⟨-, ha1, hb0, -⟩ := hp.apply_ends
  -- the two sides of the seam, read back
  have key : ∀ k : Slab (A.comp B), slabVal (relabelSlab (φ.hcomp ψ h) k) =
      ((slabVal k).1,
        (Relabelling.hcompFun A.length φ.toFun ψ.toFun (hE.homeo.symm (slabVal k).1, (slabVal k).2)).2) :=
    fun k => (slabVal_relabelSlab _ k hE hrK).trans (relabelMap_slabVal _ hE hrK k)
  refine ⟨a, b, hS, hS', fun z => ?_, fun z => ?_⟩ <;>
    refine isSmoothDomain_slabVal.injective ((key _).trans ?_)
  · rw [hS.left.slabVal_map, hS'.left.slabVal_map, slabVal_relabelSlab φ z hE (by linarith),
      relabelMap_slabVal φ hE (by linarith)]
    refine congrArg (fun q => (a (slabVal z).1, q)) ?_
    have hs := lineMap_symm_slabVal_mem hE (by linarith : A.length + 1 ≤ r) z
    have hu := lineMap_symm_slabVal_mem hE hrK (hS.left.map z)
    rw [hS.left.slabVal_map] at hu
    set t := (slabVal z).1
    set x := (slabVal z).2
    have hat : a t ≤ Real.sigmoid A.length :=
      (hp.left.strictMono.monotone (slabVal_mem z).2.1.2).trans (ha1.trans hs0.symm).le
    have huL : hE.homeo.symm (a t) ≤ A.length := by
      rw [← hE.strictMono.le_iff_le, ← hE.homeo_apply, Homeomorph.apply_symm_apply, ← hs0]
      exact hat
    obtain ⟨hum, hueq⟩ := (hspec _ hu).2.1
      (show hE.homeo.symm (a t) < A.length + η₀ by linarith)
    refine (congrArg Prod.snd hueq).trans ?_
    rcases le_or_gt t (Real.sigmoid (A.length - η)) with ht | ht
    · rw [hfix t ht]
      rfl
    · have hbig : ∀ {τ : ℝ}, Real.sigmoid (A.length - η) < τ →
          A.length - δ₁ < hE.homeo.symm τ := fun hτ => by
        have := (hE.lt_symm_iff (s := A.length - η) ⟨by linarith, by linarith⟩).2 hτ
        linarith
      have ha' : Real.sigmoid (A.length - η) < a t := by
        have := hp.left.strictMono ht
        rwa [hfix _ le_rfl] at this
      exact (congrArg Prod.snd ((hcolA _ hum).2 (hbig ha'))).trans
        (congrArg Prod.snd ((hcolA _ hs).2 (hbig ht))).symm
  · rw [hS.right.slabVal_map, hS'.right.slabVal_map, slabVal_relabelSlab ψ z hE (by linarith),
      relabelMap_slabVal ψ hE (by linarith)]
    refine congrArg (fun q => (b (slabVal z).1, q)) ?_
    have hs := lineMap_symm_slabVal_mem hE (by linarith : B.length + 1 ≤ r) z
    have hu := lineMap_symm_slabVal_mem hE hrK (hS.right.map z)
    rw [hS.right.slabVal_map] at hu
    set t := (slabVal z).1
    set x := (slabVal z).2
    have hbt : Real.sigmoid A.length ≤ b t :=
      (hb0.trans hs0.symm).ge.trans (hp.right.strictMono.monotone (slabVal_mem z).2.1.1)
    have huL : A.length ≤ hE.homeo.symm (b t) := by
      rw [← hE.strictMono.le_iff_le, ← hE.homeo_apply, ← hE.homeo_apply,
        Homeomorph.apply_symm_apply, hE.homeo_apply, ← hs0]
      exact hbt
    obtain ⟨hum, hueq⟩ := (hspec _ hu).2.2
      (show A.length - η₀ < hE.homeo.symm (b t) by linarith)
    refine (congrArg Prod.snd hueq).trans ?_
    have hshape : ((hE.homeo.symm (b t), x) : ℝ × BordismAmbient) - (A.length, 0) =
        (hE.homeo.symm (b t) - A.length, x) := by simp
    change ((hE.homeo.symm (b t), x) : ℝ × BordismAmbient) - (A.length, 0) ∈ _ at hum
    show (ψ.toFun (((hE.homeo.symm (b t), x) : ℝ × BordismAmbient) - (A.length, 0)) +
      (A.length, 0)).2 = (ψ.toFun (hE.homeo.symm t, x)).2
    rw [hshape] at hum ⊢
    rw [Prod.snd_add, add_zero]
    rcases lt_or_ge t (Real.sigmoid η) with ht | ht
    · have h₁ : hE.homeo.symm t < δ₂ :=
        ((hE.symm_lt_iff (s := η) ⟨by linarith, by linarith⟩).2 ht).trans_le hle.2.2
      have hb' : b t < Real.sigmoid (η + A.length) := by
        rw [← hshift η ⟨le_rfl, by linarith⟩]
        exact hp.right.strictMono ht
      have h₂ : hE.homeo.symm (b t) - A.length < δ₂ := by
        have := (hE.symm_lt_iff (s := η + A.length) ⟨by linarith, by linarith⟩).2 hb'
        linarith [hle.2.2]
      exact (congrArg Prod.snd ((hcolB _ hum).1 h₂)).trans
        (congrArg Prod.snd ((hcolB _ hs).1 h₁)).symm
    rcases le_or_gt t (Real.sigmoid (B.length + 1)) with ht' | ht'
    · obtain ⟨s, hts, hsI⟩ : ∃ s, t = Real.sigmoid s ∧ s ∈ Icc η (B.length + 1) := by
        refine ⟨hE.homeo.symm t, ?_, ?_⟩
        · have hmem : hE.homeo.symm t ∈ Icc (-r) r := by
            constructor
            · refine le_of_not_gt fun hc => ?_
              have := (hE.symm_lt_iff (s := -r) ⟨le_rfl, by linarith⟩).1 hc
              linarith [Real.sigmoid_le (show -r ≤ η by linarith)]
            · refine le_of_not_gt fun hc => ?_
              have := (hE.lt_symm_iff (s := r) ⟨by linarith, le_rfl⟩).1 hc
              linarith [Real.sigmoid_le (show B.length + 1 ≤ r by linarith)]
          rw [← hE.eq_sigmoid _ hmem, ← hE.homeo_apply, Homeomorph.apply_symm_apply]
        · constructor
          · refine le_of_not_gt fun hc => ?_
            exact absurd ((hE.symm_lt_iff (s := η) ⟨by linarith, by linarith⟩).1 hc) ht.not_gt
          · refine le_of_not_gt fun hc => ?_
            exact absurd ((hE.lt_symm_iff (s := B.length + 1) ⟨by linarith, by linarith⟩).1 hc)
              ht'.not_gt
      have e₁ : ∀ {u : ℝ}, u ∈ Icc (-r) r → hE.homeo.symm (Real.sigmoid u) = u := fun hu => by
        rw [← hE.eq_sigmoid _ hu, ← hE.homeo_apply, Homeomorph.symm_apply_apply]
      rw [hts, hshift s hsI, e₁ ⟨by linarith [hsI.1], by linarith [hsI.2]⟩,
        e₁ ⟨by linarith [hsI.1], by linarith [hsI.2]⟩, add_sub_cancel_right]
    · have h₁ : B.length - δ₂ < hE.homeo.symm t := by
        have := (hE.lt_symm_iff (s := B.length + 1) ⟨by linarith, by linarith⟩).2 ht'
        linarith
      have hb' : Real.sigmoid (B.length + 1 + A.length) < b t := by
        rw [← hshift (B.length + 1) ⟨by linarith, le_rfl⟩]
        exact hp.right.strictMono ht'
      have h₂ : B.length - δ₂ < hE.homeo.symm (b t) - A.length := by
        have := (hE.lt_symm_iff (s := B.length + 1 + A.length) ⟨by linarith, by linarith⟩).2 hb'
        linarith
      exact (congrArg Prod.snd ((hcolB _ hum).2 h₂)).trans
        (congrArg Prod.snd ((hcolB _ hs).2 h₁)).symm

end Seam

variable {X Y Z X' Y' Z' : BordismPoints ℤˣ} {A : MooreBordism X Y} {B : MooreBordism Y Z}
  {A' : MooreBordism X' Y'} {B' : MooreBordism Y' Z'}

/-- The comparison of the slab of a composite with the gluing of the slabs. -/
abbrev slabCompIso (A : MooreBordism X Y) (B : MooreBordism Y Z) :
    slabHom (A.comp B) ≅ slabHom A ≫ slabHom B :=
  mapCyl (slabCompDiffeo A B)

variable (φ : A.Relabelling A') (ψ : B.Relabelling B')
  (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)

/-- The comparisons of composites with gluings carry the square of a concatenated relabelling to
the square glued from the pieces. -/
theorem cell_relabelSlab_hcomp
    {σ : Tight (CobBicat.of (orientedPoints X)) (CobBicat.of (orientedPoints X'))}
    {τ : Tight (CobBicat.of (orientedPoints Y)) (CobBicat.of (orientedPoints Y'))}
    {χ : Tight (CobBicat.of (orientedPoints Z)) (CobBicat.of (orientedPoints Z'))}
    (hp : IsCellMap (f := slabHom A) (g := slabHom A') σ τ (relabelSlab φ))
    (hq : IsCellMap (f := slabHom B) (g := slabHom B') τ χ (relabelSlab ψ))
    (hpq : IsCellMap (f := slabHom (A.comp B)) (g := slabHom (A'.comp B')) σ χ
      (relabelSlab (φ.hcomp ψ h))) :
    Bicategory.whiskerRight (slabCompIso A B).hom (companion χ) ≫
        (cell σ χ (glueSquare (squareDiffeo hp) (squareDiffeo hq))).hom =
      (cell σ χ (squareDiffeo hpq)).hom ≫
        Bicategory.whiskerLeft (companion σ) (slabCompIso A' B').hom := by
  obtain ⟨a, b, hS, hS', hl, hr⟩ := exists_seam_relabelSlab_hcomp φ ψ h
  obtain ⟨a₀, b₀, h₀, h₀l, h₀r⟩ := exists_standardSeam_slabCompDiffeo A B
  obtain ⟨a₁, b₁, h₁, h₁l, h₁r⟩ := exists_standardSeam_slabCompDiffeo A' B'
  obtain ⟨c₀, c₀l, c₀r, hc₀⟩ := hS.exists_orientedChange h₀
  obtain ⟨c₁, c₁l, c₁r, hc₁⟩ := hS'.exists_orientedChange h₁
  have e₀ : Class.ofDiffeo (slabCompDiffeo A B) = Class.ofDiffeo (c₀.trans (slabCompDiffeo A B)) := by
    rw [← Class.vcomp_ofDiffeo, hc₀, Class.id_vcomp]
  have e₁ : Class.ofDiffeo (slabCompDiffeo A' B') =
      Class.ofDiffeo (c₁.trans (slabCompDiffeo A' B')) := by
    rw [← Class.vcomp_ofDiffeo, hc₁, Class.id_vcomp]
  refine cell_natural σ χ (squareDiffeo hpq) (glueSquare (squareDiffeo hp) (squareDiffeo hq)) _ _ ?_
  change Class.vcomp ((Class.ofDiffeo (slabCompDiffeo A B)).relabelOut χ) _ =
    Class.vcomp _ ((Class.ofDiffeo (slabCompDiffeo A' B')).relabelIn σ)
  rw [e₀, e₁, Class.relabelOut_ofDiffeo, Class.relabelIn_ofDiffeo]
  refine (Class.vcomp_ofDiffeo _ _).trans (Eq.trans ?_ (Class.vcomp_ofDiffeo _ _).symm)
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  show glueSquare (squareDiffeo hp) (squareDiffeo hq) (slabCompDiffeo A B (c₀ x)) =
    slabCompDiffeo A' B' (c₁ (squareDiffeo hpq x))
  rw [squareDiffeo_apply hpq x]
  rcases (hS.left.isGluing_orientedSlab hS.right hS.isGluing).exists_eq x with
    ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact (congrArg _ ((congrArg _ (c₀l z)).trans (h₀l z))).trans
      ((glueSquare_glueL _ _ z).trans ((congrArg _ (squareDiffeo_apply hp z)).trans
        ((congrArg _ ((congrArg _ (hl z)).trans (c₁l _))).trans (h₁l _)).symm))
  · exact (congrArg _ ((congrArg _ (c₀r z)).trans (h₀r z))).trans
      ((glueSquare_glueR _ _ z).trans ((congrArg _ (squareDiffeo_apply hq z)).trans
        ((congrArg _ ((congrArg _ (hr z)).trans (c₁r _))).trans (h₁r _)).symm))

end Bridge.Bord2
