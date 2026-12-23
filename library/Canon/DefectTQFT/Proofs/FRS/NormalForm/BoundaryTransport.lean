/-
Settled networks carried to another collar.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SettledLaws
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion
import Canon.DefectTQFT.Proofs.FRS.Transport.Collar
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Annulus

/-!
# Moving settled networks from collar to collar

A network is settled in every collar with the same points of depth at most `1`, the same
projection at depth `1` and the same lines over the insertions.  A motion which keeps the slice,
its normal and the discs of the insertions carries it to a network settled in the moved collar.

## Main results

* `DefectTQFT.FRS.IsCollar.comp_diffeomorph`: collars pulled back.
* `DefectTQFT.FRS.Network.IsSettled.of_collar`: change of the collar.
* `DefectTQFT.FRS.Network.IsSettled.moved`: moved networks.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A collar pulled back by a diffeomorphism which fixes the boundary. -/
theorem IsCollar.comp_diffeomorph {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] {d : X → ℝ} {π : X → X}
    (h : IsCollar d π) (B : X ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ X)
    (hB : ∀ x ∈ (𝓡∂ 2).boundary X, B x = x) : IsCollar (d ∘ B) (π ∘ B) := by
  obtain ⟨hdef, -, -, hinj, hbij⟩ := h.comp_symm B.symm
  have hfix : ∀ y, y ∈ (𝓡∂ 2).boundary X → B.symm y = y := fun y hy =>
    B.injective ((B.apply_symm_apply y).trans (hB y hy).symm)
  refine ⟨hdef, fun x hx => (h.2.1 _ hx).comp x B.contMDiff.contMDiffAt,
    fun x hx => ?_, fun x hx v hv hπ => hinj x hx v hv ?_,
    hbij.congr fun x hx => ?_⟩
  · show π (B x) = x
    rw [hB x hx, h.2.2.1 x hx]
  · have e := mfderiv_comp_apply (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓡∂ 2) x (g := B.symm)
      (f := π ∘ B) (B.symm.mdifferentiable (by simp) _)
      (((h.2.1 _ hx).comp x B.contMDiff.contMDiffAt).mdifferentiableAt (by simp)) v
    refine e.trans ?_
    rw [hπ, ContinuousLinearMap.map_zero]
    rfl
  · exact Prod.ext (hfix _ (h.2.2.2.2.mapsTo (show B x ∈ {y | d y ≤ 1} from hx)).1) rfl

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {depth depth' : X.carrier → ℝ} {proj proj' : X.carrier → X.carrier}
  {W : X.Bulk → Net.Disc X.carrier}

omit [RightRigidCategory C] in
/-- A diffeomorphism of `X × ℝ` which acts on the slice by `B` and keeps the vertical vectors
there has there the product of the differential of `B` and the identity as differential. -/
theorem mfderiv_eq_of_slice {Φ : X.carrier × ℝ → X.carrier × ℝ}
    (hΦ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ)
    {B : X.carrier → X.carrier} (hB : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ B)
    (hslice : ∀ x, Φ (x, 0) = (B x, 0))
    (hvert : ∀ x, (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1))
    (x : X.carrier) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0) v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) B x v.1 : EuclideanSpace ℝ (Fin 2)), v.2) := by
  have hi : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : X.carrier => (y, (0 : ℝ)))
      x := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd := hΦ.mdifferentiableAt (by simp) (x := (x, (0 : ℝ)))
  have h1 := mfderiv_comp_apply x hd hi v.1
  have e1 : (mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : X.carrier => (y, (0 : ℝ))) x v.1 :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (v.1, 0) :=
    (congrArg (fun L => L v.1) ((hasMFDerivAt_id (I := 𝓡∂ 2) x).prodMk
      (hasMFDerivAt_const (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x)).mfderiv :)
  have e2 : (mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : X.carrier => (B y, (0 : ℝ))) x v.1 :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) B x v.1 : EuclideanSpace ℝ (Fin 2)), 0) :=
    (congrArg (fun L => L v.1) ((hB.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x)).mfderiv :)
  rw [show Φ ∘ (fun y : X.carrier => (y, (0 : ℝ))) = fun y => (B y, (0 : ℝ)) from funext hslice]
    at h1
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0)
  have hA : L (v.1, 0) = ((mfderiv (𝓡∂ 2) (𝓡∂ 2) B x v.1 : EuclideanSpace ℝ (Fin 2)), 0) :=
    ((congrArg L e1).symm.trans h1.symm).trans e2
  have hV : L (0, 1) = (0, 1) := hvert x
  calc L v = L ((v.1, 0) + v.2 • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) := by
        congr 1
        exact Prod.ext (by simp) (by simp)
    _ = _ := by
        rw [map_add, map_smul, hA, hV]
        refine Prod.ext ?_ ?_
        · show (mfderiv (𝓡∂ 2) (𝓡∂ 2) B x v.1 : EuclideanSpace ℝ (Fin 2)) + v.2 • 0 = _
          rw [smul_zero, add_zero]
        · show (0 : ℝ) + v.2 • (1 : ℝ) = v.2
          simp

namespace Network.IsSettled

/-- **A network is settled in every collar which looks the same to it.** -/
theorem of_collar (hN : N.IsSettled D depth proj W) (h' : IsCollar depth' proj')
    (hle : ∀ x, depth' x ≤ 1 ↔ depth x ≤ 1) (heq : ∀ x, depth' x = 1 ↔ depth x = 1)
    (hproj : ∀ x, depth x = 1 → proj' x = proj x)
    (hline : ∀ b, collarLine depth' proj' (X.bdryPt b) = collarLine depth proj (X.bdryPt b)) :
    N.IsSettled D depth' proj' W := by
  obtain ⟨hcov, hmod, hcoup, hins, hrest⟩ := hN.shifted
  have hlt : ∀ x, depth' x < 1 ↔ depth x < 1 := fun x => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle, Ne, Ne, heq]
  refine { hN with
    isCollar := h'
    shifted := ⟨fun x hx => hcov x ((heq x).1 hx), fun r hr s hs => (heq _).2 (hmod r hr s hs),
      fun c hc => ?_, fun b x hx => hins b x (hline b ▸ hx),
      fun x hx => hrest x ⟨hx.1, (hle x).1 hx.2⟩⟩
    faces := fun x hx hd => hN.faces x hx (not_le.1 fun h => hd.not_ge ((hle x).2 h))
    disc_deep := fun b x hx => not_le.1 fun h => (hN.disc_deep b x hx).not_ge ((hle x).1 h) }
  obtain ⟨x₀, hx₀, hcross, hname⟩ := hcoup c hc
  refine ⟨x₀, hx₀, fun q hq => ⟨(heq _).trans (hcross q hq).1, (hlt _).trans (hcross q hq).2⟩,
    fun y hy => ?_⟩
  obtain ⟨t, ht, e⟩ := hname y hy
  exact ⟨t, ht, (hproj _ ((hcross _ ⟨Ioo_subset_Icc_self hx₀, ht⟩).1.2 rfl)).trans e⟩

variable (F : N.Motion)

/-- **A moved settled network** is settled in the moved collar. -/
theorem moved (hN : N.IsSettled D (depth ∘ F.base) (proj ∘ F.base) W)
    (hc : IsCollar depth proj) (hdeep : ∀ b, ∀ x ∈ (W b).carrier, 1 < depth x)
    (hslice : ∀ x, F.toDiffeomorph (x, 0) = (F.base x, 0))
    (hvert : ∀ x, (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (x, 0)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1))
    (hbdry : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, F.base x = x)
    (hdisc : ∀ b, ∀ p : X.carrier × ℝ, p.1 ∈ (W b).carrier → F.toDiffeomorph p = p)
    (hregion : ∀ p, (F.toDiffeomorph p).2 ^ 2 ≤ D.height (F.toDiffeomorph p).1 ↔
      p.2 ^ 2 ≤ D.height p.1)
    (hfix : ∀ s, F.toDiffeomorph (D.incl s) = D.incl s) :
    F.moved.IsSettled D depth proj W ∧
      Network.AgreeOn D.height F.moved N (⋃ b, (W b).openPart) ∧
      ∀ r, N.HasSingleExit W r → F.moved.HasSingleExit W r := by
  classical
  set Φ := F.toDiffeomorph
  set B := F.base
  -- the discs
  have hBW : ∀ b, ∀ x ∈ (W b).carrier, B x = x := fun b x hx =>
    (Prod.mk.inj ((hslice x).symm.trans (hdisc b (x, 0) hx))).1
  have hBmem : ∀ b x, B x ∈ (W b).carrier ↔ x ∈ (W b).carrier := fun b x =>
    ⟨fun h => B.injective (hBW b _ h) ▸ h, fun h => (hBW b x h).symm ▸ h⟩
  have hΦmem : ∀ b p, (Φ p).1 ∈ (W b).carrier ↔ p.1 ∈ (W b).carrier := fun b p =>
    ⟨fun h => Φ.injective (hdisc b _ h) ▸ h, fun h => (hdisc b p h).symm ▸ h⟩
  -- the region
  have hlevel : ∀ p, (Φ p).2 ^ 2 = D.height (Φ p).1 ↔ p.2 ^ 2 = D.height p.1 := by
    refine fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨s, hs⟩ : Φ p ∈ range D.incl := D.range_incl.symm ▸ hp
      rw [show p = D.incl s from Φ.injective (hs.symm.trans (hfix s).symm)]
      exact D.range_incl.subset (mem_range_self s)
    · obtain ⟨s, rfl⟩ : p ∈ range D.incl := D.range_incl.symm ▸ hp
      rw [hfix s]
      exact hp
  have hopen : ∀ p, (Φ p).2 ^ 2 < D.height (Φ p).1 ↔ p.2 ^ 2 < D.height p.1 := fun p => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hregion p, Ne, Ne, hlevel p]
  -- the ribbons
  have hdslice := mfderiv_eq_of_slice Φ.contMDiff B.contMDiff hslice hvert
  have hplanar : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1,
      Φ (N.strand r s) = (B (N.strand r s).1, 0) := fun r hr s hs => by
    rw [show N.strand r s = ((N.strand r s).1, 0) from Prod.ext rfl (hN.slice r hr s hs)]
    exact hslice _
  have hdplanar : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) B (N.strand r s).1 v.1 : EuclideanSpace ℝ (Fin 2)), v.2) :=
    fun r hr s hs v => by
      rw [show N.strand r s = ((N.strand r s).1, 0) from Prod.ext rfl (hN.slice r hr s hs)]
      exact hdslice _ v
  have hfst : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (Φ (N.strand r s)).1 = B (N.strand r s).1 := by
    intro r s hs
    by_cases hr : N.IsPlanar r
    · rw [hplanar r hr s hs]
    · simp only [Network.IsPlanar, not_forall, not_not] at hr
      obtain ⟨b, above, hv⟩ := hr
      have h := (W b).openPart_subset_carrier (hN.column b r above hv s hs)
      rw [hdisc b _ h, hBW b _ h]
  have hvert' : ∀ b r above, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
      F.moved.strand r s = N.strand r s := fun b r above hv s hs =>
    hdisc b _ ((W b).openPart_subset_carrier (hN.column b r above hv s hs))
  have himage : ∀ r x, (B x ∈ (fun s => (F.moved.strand r s).1) '' Icc 0 1 ↔
      x ∈ (fun s => (N.strand r s).1) '' Icc 0 1) := fun r x =>
    ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, B.injective ((hfst r s hs).symm.trans e)⟩,
      fun ⟨s, hs, e⟩ => ⟨s, hs, (hfst r s hs).trans (congrArg B e)⟩⟩
  have hpimage : ∀ c x, (B x ∈ F.moved.plaque c '' RibbonGraphB.unitSquare ↔
      x ∈ N.plaque c '' RibbonGraphB.unitSquare) := fun c x =>
    ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, B.injective e⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, congrArg B e⟩⟩
  have htrace : ∀ x, B x ∈ F.moved.trace ↔ x ∈ N.trace := fun x => by
    simp only [Network.trace, mem_union, mem_iUnion]
    exact or_congr (exists_congr fun c => hpimage c x) (exists_congr fun r => himage r x)
  have htraceW : ∀ b, ∀ x ∈ (W b).carrier, x ∈ F.moved.trace ↔ x ∈ N.trace := fun b x hx => by
    rw [← htrace x, hBW b x hx]
  have hline : ∀ x, N.IsOnBoundaryLine x → F.moved.IsOnBoundaryLine (B x) := fun x h =>
    h.imp (fun ⟨r, hr, hx⟩ => ⟨r, hr, (himage r x).2 hx⟩)
      fun ⟨c, hc, hx⟩ => ⟨c, hc, (hpimage c x).2 hx⟩
  have hdisjoint : ∀ c b, Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (W b).carrier →
      Disjoint (F.moved.plaque c '' RibbonGraphB.unitSquare) (W b).carrier := by
    rintro c b h
    rw [disjoint_left] at h ⊢
    rintro _ ⟨q, hq, rfl⟩ hm
    exact h (mem_image_of_mem _ hq) ((hBmem b _).1 hm)
  have hsubset : ∀ c b, N.plaque c '' RibbonGraphB.unitSquare ⊆ (W b).openPart →
      F.moved.plaque c '' RibbonGraphB.unitSquare ⊆ (W b).openPart := by
    rintro c b h _ ⟨q, hq, rfl⟩
    show B (N.plaque c q) ∈ _
    rw [hBW b _ ((W b).openPart_subset_carrier (h (mem_image_of_mem _ hq)))]
    exact h (mem_image_of_mem _ hq)
  have hin : ∀ {x}, x ∈ (𝓡∂ 2).interior X.carrier → B x ∈ (𝓡∂ 2).interior X.carrier := by
    intro x hx
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff] at hx ⊢
    rwa [← IsLocalDiffeomorph.preimage_boundary (by simp) B.isLocalDiffeomorph] at hx
  obtain ⟨hcov, hmod, hcoup, hins, hrest⟩ := hN.shifted
  refine ⟨{
    isCollar := hc
    shifted := ⟨fun y hy => ?_, fun r hr s hs => ?_, fun c hc' => ?_, fun b y hy => ?_,
      fun y hy => ?_⟩
    faces := ?_
    fragment := fun b => ⟨(hN.fragment b).1, (hN.fragment b).2.1, fun c hc' =>
      ⟨((hN.fragment b).2.2 c hc').1, hsubset c b ((hN.fragment b).2.2 c hc').2⟩⟩
    boundaryField := hN.boundaryField
    boundary := fun c hc' => ⟨(hN.boundary c hc').1, fun b =>
      hdisjoint c b ((hN.boundary c hc').2 b)⟩
    vertex := hN.vertex
    edge := hN.edge
    apart := fun c hc' b => (hN.apart c hc' b).imp (hdisjoint c b) (hsubset c b)
    target := hN.target
    free := hN.free
    slice := fun r hr s hs => congrArg Prod.snd (hplanar r hr s hs)
    inside := fun r hr s hs => ?_
    framing := fun r hr hp s hs => ?_
    leg := fun b r hb => ⟨?_, fun hneg s hs => ?_⟩
    disc_deep := hdeep
    region := ⟨fun r s hs => (hopen _).2 (hN.region.inner r s hs),
      fun e he => (hlevel _).2 (hN.region.free_end e he)⟩
    column := fun b r above hv s hs => ?_
    slab := fun b r above hv s hs => ?_
    exits := fun b => ?_ }, ⟨?_, ?_⟩, fun r hr => ?_⟩
  -- the shifted boundary
  · obtain ⟨x, rfl⟩ := B.surjective y
    exact hline x (hcov x hy)
  · show depth (Φ (N.strand r s)).1 = 1
    rw [hfst r s hs]
    exact hmod r hr s hs
  · obtain ⟨x₀, hx₀, hq, hn⟩ := hcoup c hc'
    exact ⟨x₀, hx₀, hq, hn⟩
  · obtain ⟨x, rfl⟩ := B.surjective y
    exact (hins b x hy).imp (fun ⟨r, hr, hx⟩ => ⟨r, hr, (himage r x).2 hx⟩)
      fun ⟨c, hc', hx⟩ => ⟨c, hc', (hpimage c x).2 hx⟩
  · obtain ⟨x, rfl⟩ := B.surjective y
    have hsh : x ∈ N.shadow := by
      obtain ⟨hy', -⟩ := hy
      simp only [Network.shadow, mem_union, mem_iUnion] at hy' ⊢
      exact hy'.imp (fun ⟨c, h⟩ => ⟨c, (hpimage c x).1 h⟩)
        fun ⟨r, hr, h⟩ => ⟨r, hr, (himage r x).1 h⟩
    exact (hrest x ⟨hsh, hy.2⟩).imp (hline x) fun ⟨b, r, hr, hx⟩ =>
      ⟨b, r, hr, (himage r x).2 hx⟩
  -- the faces
  · have hopen' : ∀ x, (∃ b, B x ∈ (W b).openPart) ↔ ∃ b, x ∈ (W b).openPart := fun x => by
      refine exists_congr fun b => ⟨fun h => ?_, fun h => ?_⟩
      · have hx := (hBmem b x).1 ((W b).openPart_subset_carrier h)
        rwa [hBW b x hx] at h
      · rwa [hBW b x ((W b).openPart_subset_carrier h)]
    have hcone : ∀ b x, B x ∈ (W b).cone F.moved.trace ↔ x ∈ (W b).cone N.trace := fun b x => by
      constructor
      · rintro ⟨hx, p, ⟨hp, hpr⟩, hs⟩
        have e := hBW b x ((hBmem b x).1 hx)
        rw [e] at hx hs
        exact ⟨hx, p, ⟨(htraceW b p ((W b).rim_subset_carrier hpr)).1 hp, hpr⟩, hs⟩
      · rintro ⟨hx, p, ⟨hp, hpr⟩, hs⟩
        rw [hBW b x hx]
        exact ⟨hx, p, ⟨(htraceW b p ((W b).rim_subset_carrier hpr)).2 hp, hpr⟩, hs⟩
    have hconed : ∀ x, B x ∈ F.moved.coned W ↔ x ∈ N.coned W := fun x => by
      simp only [Network.coned, mem_union, Set.mem_sdiff, mem_iUnion]
      exact or_congr (and_congr (htrace x) (not_congr (hopen' x))) (exists_congr fun b => hcone b x)
    intro y hy hd
    obtain ⟨x, rfl⟩ := B.surjective y
    obtain ⟨e⟩ := hN.faces x (fun h => hy ((hconed x).2 h)) hd
    have himg : B.toHomeomorph '' connectedComponentIn (N.coned W)ᶜ x =
        connectedComponentIn (F.moved.coned W)ᶜ (B x) := by
      rw [B.toHomeomorph.image_connectedComponentIn
        (show x ∈ (N.coned W)ᶜ from fun h => hy ((hconed x).2 h))]
      refine congrArg (connectedComponentIn · (B x)) (Set.ext fun z => ?_)
      obtain ⟨w, rfl⟩ := B.surjective z
      refine ⟨?_, fun h => ⟨w, fun h' => h ((hconed w).2 h'), rfl⟩⟩
      rintro ⟨w', hw', e'⟩
      obtain rfl : w' = w := B.injective e'
      exact fun h => hw' ((hconed _).1 h)
    exact ⟨((Homeomorph.setCongr himg).symm.trans (B.toHomeomorph.image _).symm).trans e⟩
  -- the ribbons
  · show (Φ (N.strand r s)).1 ∈ _
    rw [hfst r s (Ioc_subset_Icc_self hs)]
    exact hin (hN.inside r hr s hs)
  · show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
      EuclideanSpace ℝ (Fin 2) × ℝ) = _
    refine (hdplanar r hr s (Ioo_subset_Icc_self hs) _).trans ?_
    rw [hN.framing r hr hp s hs]
    exact Prod.ext (ContinuousLinearMap.map_zero _) rfl
  · show Φ (N.strand r 0) = _
    rw [(hN.leg b r hb).1, hslice, hbdry _ (X.bdryPt_boundary b)]
  · have hsI := Ioo_subset_Icc_self hs
    have hr : N.IsPlanar r := fun b' above ⟨c, hc', hl⟩ => by
      obtain ⟨c₁, hc₁, hl₁⟩ := hb
      obtain ⟨rfl, -⟩ := Network.eq_of_mem_legs (N := N) (List.mem_of_getElem? hl)
        (List.mem_of_getElem? hl₁)
      exact absurd (hc'.symm.trans hc₁) (by simp)
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
        EuclideanSpace ℝ (Fin 2) × ℝ).1 = 0 ∨ IsPositivePair X.orientation (Φ (N.strand r s)).1
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
        EuclideanSpace ℝ (Fin 2) × ℝ).1 (curveVelocity (F.moved.strand r) s).1
    rw [show curveVelocity (F.moved.strand r) s = _ from
      curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) hsI]
    have e1 := congrArg Prod.fst (hdplanar r hr s hsI (N.framing r s))
    have e2 := congrArg Prod.fst (hdplanar r hr s hsI (curveVelocity (N.strand r) s))
    refine ((hN.leg b r hb).2 hneg s hs).imp
      (fun h => ?_) fun h => ?_
    · refine e1.trans ?_
      show mfderiv (𝓡∂ 2) (𝓡∂ 2) B (N.strand r s).1 (N.framing r s).1 = 0
      rw [h]
      exact ContinuousLinearMap.map_zero _
    have key : ∀ {p p' : X.carrier} {a a' b b' : EuclideanSpace ℝ (Fin 2)}, p = p' → a = a' →
        b = b' → IsPositivePair X.orientation p' a' b' → IsPositivePair X.orientation p a b := by
      rintro p _ a _ b _ rfl rfl rfl h
      exact h
    exact key (hfst r s hsI) e1 e2 ((isPositivePair_map_iff F.preserves_base).2 h)
  · show (F.moved.strand r s).1 ∈ _
    rw [hvert' b r above hv s hs]
    exact hN.column b r above hv s hs
  · rw [hvert' b r above hv s hs]
    exact hN.slab b r above hv s hs
  -- the exits
  · obtain ⟨R, t, hR, hRW, ht, htr, hsq, hconf⟩ := hN.exits b
    refine ⟨R, t, hR, hRW, ht, fun x hx hd => (htraceW b x hx).trans (htr x hx hd),
      fun c q hq hm => ?_, fun ρ hρ i s hs hm hd s' hs' hle => ?_⟩
    · have hm' := (hBmem b _).1 hm
      show dist ((W b).coord (B (N.plaque c q))) _ < R
      rw [hBW b _ hm']
      exact hsq c q hq hm'
    · have hm' : (N.strand i s).1 ∈ (W b).carrier := (hΦmem b _).1 hm
      have hd' : dist ((W b).coord (N.strand i s).1) (W b).centre ≤ ρ := by
        rwa [show F.moved.strand i s = N.strand i s from hdisc b _ hm'] at hd
      obtain ⟨h1, h2⟩ := hconf ρ hρ i s hs hm' hd' s' hs' hle
      rw [show F.moved.strand i s' = N.strand i s' from hdisc b _ h1]
      exact ⟨h1, h2⟩
  -- the figures over the discs
  · have hev : ∀ {p : X.carrier × ℝ} {b}, p.1 ∈ (W b).openPart → ⇑Φ =ᶠ[𝓝 p] id := fun {p b} h =>
      mem_of_superset (((W b).isOpen_openPart.preimage continuous_fst).mem_nhds h)
        fun q hq => hdisc b q ((W b).openPart_subset_carrier hq)
    have hd1 : ∀ {p : X.carrier × ℝ} {b}, p.1 ∈ (W b).openPart → ∀ v,
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p v :
          EuclideanSpace ℝ (Fin 2) × ℝ) = v := fun {p b} h v => by
      rw [(hev h).mfderiv_eq, mfderiv_id]
      rfl
    have hid : ∀ z ∈ N.strandFigure D.height, z.1.1 ∈ ⋃ b, (W b).openPart →
        movePoint Φ z = z := fun z _ hz => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz
      exact figurePoint_ext (hdisc b _ ((W b).openPart_subset_carrier hb)) (hd1 hb _) (hd1 hb _)
    rw [F.strandFigure_moved hopen]
    refine Set.ext fun z => ⟨?_, fun ⟨hz, hz'⟩ => ⟨⟨z, hz, hid z hz hz'⟩, hz'⟩⟩
    rintro ⟨⟨y, hy, rfl⟩, hz⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz
    have hy' : y.1.1 ∈ ⋃ b, (W b).openPart := by
      have he := hdisc b (Φ y.1) ((W b).openPart_subset_carrier hb)
      exact mem_iUnion.2 ⟨b, Φ.injective he ▸ hb⟩
    rw [hid y hy hy']
    exact ⟨hy, hy'⟩
  · have hall : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, (∃ b, B (N.plaque c q) ∈ (W b).openPart) →
        ∀ q' ∈ RibbonGraphB.unitSquare, B (N.plaque c q') = N.plaque c q' := by
      rintro c q hq ⟨b, hb⟩ q' hq'
      rcases hN.coupon_cases c with h | ⟨-, -, b', hb'⟩
      · exact absurd ((hBmem b _).1 ((W b).openPart_subset_carrier hb))
          (disjoint_left.1 (h b) (mem_image_of_mem _ hq))
      · exact hBW b' _ ((W b').openPart_subset_carrier (hb' (mem_image_of_mem _ hq')))
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨c, hw, ρ, hρ, hρ'⟩, q, hq⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hq
      rw [hρ q] at hb
      exact ⟨⟨c, hw, ρ, fun z => (hρ z).trans
        (Prod.ext (hall c _ (ρ q).2 ⟨b, hb⟩ _ (ρ z).2) rfl), hρ'⟩, q, hq⟩
    · rintro ⟨⟨c, hw, ρ, hρ, hρ'⟩, q, hq⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hq
      rw [hρ q] at hb
      have hb' : B (N.plaque c (ρ q)) ∈ (W b).openPart := by
        rwa [hBW b _ ((W b).openPart_subset_carrier hb)]
      exact ⟨⟨c, hw, ρ, fun z => (hρ z).trans
        (Prod.ext (hall c _ (ρ q).2 ⟨b, hb'⟩ _ (ρ z).2).symm rfl), hρ'⟩, q, hq⟩
  -- the single exit
  · set S := fun b => (W b).shrink (r b) (hr.bound b).1 (hr.bound b).2.le with hS
    have hSW : ∀ b, (S b).openPart ⊆ (W b).carrier := fun b =>
      (S b).openPart_subset_carrier.trans ((W b).carrier_shrink_subset _ _)
    have hann : ∀ b, F.moved.trace ∩ ((W b).carrier \ (S b).openPart) =
        N.trace ∩ ((W b).carrier \ (S b).openPart) := fun b =>
      Set.ext fun x => and_congr_left fun hx => htraceW b x hx.1
    refine ⟨hr.bound, fun b => ⟨?_, ?_⟩, fun b => ?_, fun b => ?_, fun b c hc' => ?_,
      fun b i above hv s hs => ?_, fun b => ?_⟩
    · refine fun x hx y hy => (hr.rim b).1 ?_ ?_
      exacts [⟨(htraceW b x ((W b).carrier_shrink_subset _ _ ((S b).rim_subset_carrier hx.2))).1
        hx.1, hx.2⟩, ⟨(htraceW b y ((W b).carrier_shrink_subset _ _
          ((S b).rim_subset_carrier hy.2))).1 hy.1, hy.2⟩]
    · refine (hr.rim b).2.congr (W b).isOpen_openPart ?_ (Set.ext fun x =>
        and_congr_left fun hx => (htraceW b x ((W b).openPart_subset_carrier hx)).symm)
      rintro x ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      rw [mem_preimage, Metric.mem_sphere] at hx2
      rw [mem_preimage, Metric.mem_ball]
      exact hx2.trans_lt (hr.bound b).2
    · rw [hann b]
      exact hr.connected b
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hr.planar b
      have hk : ∀ {c q}, F.moved.plaque c q ∈ (W b).carrier → F.moved.plaque c q = N.plaque c q :=
        fun h => hBW b _ ((hBmem b _).1 h)
      have hs' : ∀ {i s}, (F.moved.strand i s).1 ∈ (W b).carrier →
          F.moved.strand i s = N.strand i s := fun h => hdisc b _ ((hΦmem b _).1 h)
      refine ⟨fun c q hq hm => ?_, fun c q hq hm => h2 c q hq (hk hm.1 ▸ hm :),
        fun i s hs hm => ?_, fun i s hs hm => ?_, fun i s hs hm => h5 i s hs (hs' hm.1 ▸ hm :)⟩
      · rintro _ ⟨q', hq', rfl⟩
        have h := h1 c q hq (hk hm.1 ▸ hm :) (mem_image_of_mem _ hq')
        show B (N.plaque c q') ∈ _
        rwa [hBW b _ h.1]
      · have e := hs' hm.1
        rw [e] at hm ⊢
        exact h3 i s hs hm
      · have hm' : (N.strand i s).1 ∈ _ := (hs' hm.1) ▸ hm
        show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand i s)
          (N.framing i s) : EuclideanSpace ℝ (Fin 2) × ℝ) = _
        rw [h4 i s hs hm', show N.strand i s = ((N.strand i s).1, 0) from
          Prod.ext rfl (h3 i s hs hm')]
        exact hvert _
    · rintro _ ⟨q, hq, rfl⟩
      have h := hr.inner b c hc' (mem_image_of_mem _ hq)
      show B (N.plaque c q) ∈ _
      rwa [hBW b _ (hSW b h)]
    · rw [hvert' b i above hv s hs]
      exact hr.column b i above hv s hs
    · obtain ⟨t, ht⟩ := hr.gap b
      have hin : (W b).radius < (W b).centre 0 := (W b).centred.resolve_left fun h0 => by
        have hb := hN.disc_deep b _ ((W b).openPart_subset_carrier (W b).centrePt_mem_openPart)
        have hb' : (W b).centrePt ∈ (𝓡∂ 2).boundary X.carrier := by
          show (𝓡∂ 2).IsBoundaryPoint _
          rw [Net.isBoundaryPoint_iff_zero (W b).chart (W b).centrePt_mem_source]
          exact (congrArg (fun z => z 0) (W b).coord_centrePt).trans h0
        rw [(hN.isCollar.1.eq_zero_iff _).2 hb'] at hb
        linarith
      refine ⟨t, fun ρ hρ hm => ht ρ hρ ((htraceW b _ ?_).1 hm)⟩
      obtain ⟨h1, h2⟩ := DefectTQFT.FRS.polar_mem_disc hin (hr.bound b).1.le le_rfl hρ t
      have h3 := (W b).mem_target h1 h2
      refine ⟨by rw [← (W b).coord_source]; exact (W b).coord.map_target h3, ?_⟩
      rwa [mem_preimage, (W b).coord.right_inv h3]

end Network.IsSettled

end DefectTQFT.FRS

end
