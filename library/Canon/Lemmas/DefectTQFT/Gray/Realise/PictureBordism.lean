/-
Bordisms from triangulated pictures.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Pictured
import Canon.Lemmas.DefectTQFT.Gray.Realise.ChartTransition
import Canon.Lemmas.DefectTQFT.Gray.Realise.StratumDimension
import Canon.Lemmas.DefectTQFT.Bord.Refinement
import Canon.DefectTQFT.Bord.Category

/-!
# Bordisms from triangulated pictures

A triangulation of part of a regular or bent picture that contains two objects, near each of
which the picture is that of a cylinder on it, is a bordism between them pictured in it, provided
that near every other vertex the picture is that of a complex modelled at a vertex there.

## Main results

* `DefectTQFT.StratifiedComplex.SpaceChart.end_of_marking`,
  `DefectTQFT.StratifiedComplex.SpaceChart.exists_end`: an end of a drawn or triangulated drawing.
* `DefectTQFT.exists_bordism_of_picture`: the bordism.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*} [Fintype ι]
  {lab : (ι → ℝ) → Option (Σ i, L i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ} {X Y : Set (ι → ℝ)}

omit [Fintype ι] in
/-- A point of a complex is at the sum of its coordinates of the places of the vertices. -/
theorem StratifiedComplex.evalAt_single_point {c : ℕ} {P : StratifiedComplex L c} (g : ℕ → ι → ℝ)
    (y : P.Space) {v : ℕ} (hy : y.1 = Pi.single v 1) : evalAt P g y = g v := by
  rw [evalAt_eq_sum P g y (s := {v}) (by
      rw [Finset.singleton_subset_iff]
      exact subset_vertexFinset y.2.2.2.1 ((ne_zero_iff_mem_support y v).1 (by simp [hy])))
    (fun j hj => by
      rw [← ne_zero_iff_mem_support, hy] at hj
      exact Finset.mem_singleton.2 (by_contra fun h => hj (Pi.single_eq_of_ne h _)))]
  simp [hy]

/-- A complex of the lower dimension marked in a drawn one, near which the drawing is that of a
complex with this one as an end at the same places, is an end: it has its labels and the same
links at its vertices. -/
theorem StratifiedComplex.SpaceChart.end_of_marking {P Q : StratifiedComplex L 0}
    (C : SpaceChart P X lab vol) {M : StratifiedComplex L 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f M.vertices) (hPface : ∀ s ∈ M.faces, s.image f ∈ P.faces)
    {ρ : M.Space → ι → ℝ} (hsit : C.SitsThrough M f ρ)
    (C' : SpaceChart Q Y lab vol) {f' : ℕ → ℕ} (hf' : Set.InjOn f' M.vertices)
    (hlab' : ∀ s ∈ M.faces, Q.label (s.image f') = M.label s)
    (hC' : C'.SitsThrough M f' ρ)
    (hXY : ∀ x, ∀ᶠ r in 𝓝 (ρ x), r ∈ X ↔ r ∈ Y) {R : ℕ → StratifiedComplex L 1}
    {fR : ℕ → ℕ}
    (hQ : ∀ u ∈ M.vertices, EquivalentRel (M.link u).faces (Q.link (f' u), f') (R u, fR)) :
    (∀ s ∈ M.faces, P.label (s.image f) = M.label s) ∧
      ∀ u ∈ M.vertices, EquivalentRel (M.link u).faces (P.link (f u), f) (R u, fR) := by
  classical
  have hsub : ∀ {s}, s ∈ M.faces → (s : Set ℕ) ⊆ M.vertices := fun hs v hv =>
    mem_vertices_of_mem hs hv
  have hQface : ∀ s ∈ M.faces, s.image f' ∈ Q.faces := fun s hs => by
    rw [mem_faces, hlab' s hs]
    exact hs
  have point : ∀ (m : ℕ → ℕ) (S : StratifiedComplex L 0), (∀ s ∈ M.faces, s.image m ∈ S.faces) →
      Set.InjOn m M.vertices → ∀ x : M.Space, ∃ y : S.Space,
        y.1 = markPoint m M.vertexFinset x.1 ∧ S.support y.1 = (M.support x.1).image m := by
    intro m S hS hm x
    have e := markPoint_support M m x
    have hms := markPoint_mem_points (hS _ x.2.2.2.1) (hm.mono (hsub x.2.2.2.1)) x.2.1
      (sum_eq_one M x (Finset.filter_subset _ _) subset_rfl)
    refine ⟨⟨_, hms⟩, e, Finset.ext fun i => ?_⟩
    rw [← ne_zero_iff_mem_support]
    constructor
    · intro hi
      obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      exact Finset.mem_image.2 ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
    · intro hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      show markPoint m (M.support x.1) x.1 (m v) ≠ 0
      rw [e, markPoint_apply hm (subset_vertexFinset x.2.2.2.1 hv)]
      exact (ne_zero_iff_mem_support x v).2 hv
  refine ⟨fun s hs => ?_, fun u hu => ?_⟩
  · obtain ⟨w, hw⟩ : ∃ x : M.Space, M.support x.1 = s := by
      have hne : (s.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 (nonempty_of_mem_faces hs)).ne'
      refine ⟨⟨fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0, mem_points_of_mem_faces hs
        (fun v => by split_ifs <;> positivity) (fun v hv => if_neg hv)
        (by simp [hne])⟩, Finset.ext fun v => ?_⟩
      rw [← ne_zero_iff_mem_support]
      by_cases hv : v ∈ s <;> simp [hv, hne]
    obtain ⟨y, hy, hys⟩ := point f P hPface hf w
    obtain ⟨y', hy', hys'⟩ := point f' Q hQface hf' w
    have e := C.labelAt_eq y
    rw [hsit w y hy, ← hC' w y' hy', ← C'.labelAt_eq] at e
    simp only [labelAt, hys, hys', hw] at e
    rw [e, hlab' s hs]
  · obtain ⟨xu, hxu⟩ : ∃ x : M.Space, x.1 = Pi.single u 1 :=
      ⟨⟨(Pi.single u 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {u}) hu
        (fun v => by by_cases h : v = u <;> simp [h])
        (fun v hv => Pi.single_eq_of_ne (by simpa using hv) _) (by simp)⟩, rfl⟩
    have single : ∀ (m : ℕ → ℕ), markPoint m M.vertexFinset xu.1 = Pi.single (m u) 1 := fun m => by
      funext j
      rw [markPoint, Finset.sum_filter, Finset.sum_eq_single_of_mem u (mem_vertexFinset.2 hu)
        fun v _ hv => by simp [hxu, hv]]
      simp [hxu, Pi.single_apply, eq_comm]
    obtain ⟨pv, hpv, -⟩ := point f P hPface hf xu
    obtain ⟨qw, hqw, -⟩ := point f' Q hQface hf' xu
    rw [single] at hpv hqw
    have hp : (C.toHomeomorph pv).1 = ρ xu := hsit xu pv (hpv.trans (single f).symm)
    have hlink : ∀ s ∈ (M.link u).faces, u ∉ s ∧ insert u s ∈ M.faces := fun s hs => by
      by_cases hus : u ∈ s
      · simp [mem_faces, link, hus] at hs
      · have hne := nonempty_of_mem_faces hs
        refine ⟨hus, ?_⟩
        simpa [mem_faces, link, hus, hne.ne_empty] using hs
    refine C.equivalentRel_link_of_chart C' pv hpv qw hqw
      (hp.trans (hC' xu qw (hqw.trans (single f').symm)).symm) (hp ▸ hXY xu)
      (fun s hs => ?_) (fun s hs ω hω hω1 => ?_) (hQ u hu)
    · obtain ⟨hus, hs'⟩ := hlink s hs
      exact ⟨hus, hf.mono (by simpa using hsub hs'), hf'.mono (by simpa using hsub hs')⟩
    · obtain ⟨z, -, hz⟩ := exists_point_markPoint (hlink s hs).2 hω hω1
      obtain ⟨y, hy, -⟩ := point f P hPface hf z
      refine ⟨y, hy.trans (hz f), fun y' hy' => ?_⟩
      rw [hsit z y hy, hC' z y' (hy'.trans (hz f').symm)]

/-- A complex of the lower dimension whose simplices are simplices of a triangulated drawing,
near which the drawing is that of a complex with this one as an end, is an end of the triangulated
one: embedded with its labels and with the same links at its vertices. -/
theorem StratifiedComplex.SpaceChart.exists_end [DecidableEq (ι → ℝ)]
    {P Q : StratifiedComplex L 0} (C : SpaceChart P X lab vol) {g : ℕ → ι → ℝ}
    (hgP : Set.InjOn g P.vertices) (hC : ∀ x, (C.toHomeomorph x).1 = evalAt P g x)
    {M : StratifiedComplex L 1} {gM : ℕ → ι → ℝ} (hgM : Set.InjOn gM M.vertices)
    (hface : ∀ s ∈ M.faces, ∃ s' ∈ P.faces, s'.image g = s.image gM)
    (C' : SpaceChart Q Y lab vol) {f' : ℕ → ℕ} (hf' : Set.InjOn f' M.vertices)
    (hlab' : ∀ s ∈ M.faces, Q.label (s.image f') = M.label s)
    (hC' : C'.SitsThrough M f' (evalAt M gM))
    (hXY : ∀ x, ∀ᶠ r in 𝓝 (evalAt M gM x), r ∈ X ↔ r ∈ Y) {R : ℕ → StratifiedComplex L 1}
    {fR : ℕ → ℕ}
    (hQ : ∀ u ∈ M.vertices, EquivalentRel (M.link u).faces (Q.link (f' u), f') (R u, fR)) :
    ∃ f : ℕ → ℕ, Set.InjOn f M.vertices ∧ (∀ v ∈ M.vertices, g (f v) = gM v) ∧
      (∀ s ∈ M.faces, P.label (s.image f) = M.label s) ∧ C.SitsThrough M f (evalAt M gM) ∧
      ∀ u ∈ M.vertices, EquivalentRel (M.link u).faces (P.link (f u), f) (R u, fR) := by
  obtain ⟨f, hf, hgf, hP, hplace⟩ := exists_marking hgP hgM hface
  have hsit : C.SitsThrough M f (evalAt M gM) := fun x y hy => (hC y).trans (hplace x y hy)
  obtain ⟨hl, hc⟩ := C.end_of_marking hf hP hsit C' hf' hlab' hC' hXY hQ
  exact ⟨f, hf, hgf, hl, hsit, hc⟩

open CategoryTheory in
/-- A triangulated part of a bent picture containing two objects, near each of which it is that of a
cylinder on the object, is a bordism between them, if near every other vertex it is that of a
complex modelled at a vertex there. -/
theorem exists_bordism_of_picture {D : DefectData.{u} 3} {M N : DefectObj D}
    {μ : (Fin 3 → ℝ) → Mark D.Label} {X X₀ : Set (Fin 3 → ℝ)} (hX : IsBentPicture μ X₀)
    (hXX₀ : X ⊆ X₀) (T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (hT : T.faces.Finite)
    (hTX : T.space = X)
    (hconst : ∀ σ ∈ T.faces, ∀ w w' : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 < w v) →
      (∀ v ∈ σ, 0 < w' v) → ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 →
      (μ (∑ v ∈ σ, w v • v)).stratum = (μ (∑ v ∈ σ, w' v • v)).stratum)
    {gM gN : ℕ → Fin 3 → ℝ} (hgM : Set.InjOn gM M.complex.vertices)
    (hgN : Set.InjOn gN N.complex.vertices) (hMT : ∀ s ∈ M.complex.faces, s.image gM ∈ T.faces)
    (hNT : ∀ s ∈ N.complex.faces, s.image gN ∈ T.faces)
    (hdisj : Disjoint (gM '' M.complex.vertices) (gN '' N.complex.vertices))
    (hM : ∃ Y κ, (Prebordism.cylinder M).IsPictured Y μ (evalAt M.complex gM) κ ∧
      ∀ x, ∀ᶠ r in 𝓝 (evalAt M.complex gM x), r ∈ X ↔ r ∈ Y)
    (hN : ∃ Y κ, (Prebordism.cylinder N).IsPictured Y μ κ (evalAt N.complex gN) ∧
      ∀ x, ∀ᶠ r in 𝓝 (evalAt N.complex gN x), r ∈ X ↔ r ∈ Y)
    (hmodel : ∀ p, {p} ∈ T.faces → p ∉ gM '' M.complex.vertices → p ∉ gN '' N.complex.vertices →
      ∃ (Q : StratifiedComplex D.Label 0) (Y : Set (Fin 3 → ℝ))
        (μ' : (Fin 3 → ℝ) → Mark D.Label) (C' : SpaceChart Q Y (markLabel μ')
          (markVolume μ' fun _ => [])) (w : ℕ) (qw : Q.Space),
        qw.1 = Pi.single w 1 ∧ (C'.toHomeomorph qw).1 = p ∧ (∀ᶠ r in 𝓝 p, r ∈ X ↔ r ∈ Y) ∧
        SpaceChart.AgreeAt (markLabel μ) (markVolume μ fun _ => []) (markLabel μ')
          (markVolume μ' fun _ => []) p ∧ IsModelledAt D.adjacency Q w) :
    ∃ W : DefectBordism M N,
      W.toPrebordism.IsPictured X μ (evalAt M.complex gM) (evalAt N.complex gN) := by
  classical
  subst hTX
  have htame := hX.isTame
  -- the open simplices lie in strata
  have hin : ∀ σ ∈ T.faces, ∀ (k : ℕ) (q : Fin k → Fin 3 → ℝ), Function.Injective q →
      Finset.univ.image q = σ → ∀ ω ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < ω a) →
      ∑ a, ω a • q a ∈ X₀ ∧ (μ (∑ a, ω a • q a)).stratum =
        (μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)).stratum := by
    intro σ hσ k q hq hqσ ω hω hω0
    subst hqσ
    have : Nonempty (Fin k) := Finset.univ_nonempty_iff.1
      (Finset.image_nonempty.1 (T.nonempty_of_mem_faces hσ))
    have hinv : ∀ b, Function.invFun q (q b) = b := Function.leftInverse_invFun hq
    have hsum : ∑ v ∈ Finset.univ.image q, ω (Function.invFun q v) • v = ∑ a, ω a • q a := by
      rw [Finset.sum_image fun a _ b _ e => hq e]
      simp only [hinv]
    have h1 : ∑ v ∈ Finset.univ.image q, ω (Function.invFun q v) = 1 := by
      rw [Finset.sum_image fun a _ b _ e => hq e]
      simp only [hinv]
      exact hω.2
    rw [← hsum]
    have hc : (0 : ℝ) < (Finset.univ.image q).card := by
      exact_mod_cast Finset.card_pos.2 (T.nonempty_of_mem_faces hσ)
    exact ⟨hXX₀ <| T.convexHull_subset_space hσ (Finset.mem_convexHull'.2
        ⟨_, fun v _ => (hω0 _).le, h1, rfl⟩),
      hconst _ hσ _ (fun _ => ((Finset.univ.image q).card : ℝ)⁻¹) (fun v _ => hω0 _)
        (fun _ _ => inv_pos.2 hc) h1
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])⟩
  have hind : ∀ σ ∈ T.faces, ∀ (k : ℕ) (q : Fin k → Fin 3 → ℝ), Function.Injective q →
      Finset.univ.image q = σ → ∀ b : Fin k → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0 := by
    intro σ hσ k q hq hqσ b hb hbq
    have := (T.indep hσ).comp_embedding
      ⟨fun a => ⟨q a, hqσ ▸ Finset.mem_image_of_mem q (Finset.mem_univ a)⟩,
        fun a c e => hq (congrArg Subtype.val e)⟩
    exact funext fun a => affineIndependent_iff.1 this Finset.univ b hb hbq a (Finset.mem_univ a)
  have hlab : ∀ σ ∈ T.faces, ∃ x : Σ i, D.Label i, σ.card + 0 ≤ x.1 + 1 ∧
      (∀ w : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 < w v) → ∑ v ∈ σ, w v = 1 →
        markLabel μ (∑ v ∈ σ, w v • v) = some x) ∧
      (σ.card + 0 = x.1 + 1 → ∀ q : Fin σ.card → Fin 3 → ℝ, Function.Injective q →
        (∀ a, q a ∈ σ) → markVolume μ (fun _ => []) σ.card q ≠ 0) := by
    intro σ hσ
    let e : Fin σ.card → Fin 3 → ℝ := fun a => (σ.equivFin.symm a).1
    have he : Function.Injective e := fun a b h => σ.equivFin.symm.injective (Subtype.ext h)
    have hef : Finset.univ.image e = σ := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun a _ => (σ.equivFin.symm a).2)
      (by rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin])
    refine ⟨(μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)).stratum, ?_, fun w hw hw1 => ?_,
      fun hc q hq hqσ => htame.ne_zero _ σ.card q ?_ hc
        (hin σ hσ _ q hq ?_) (hind σ hσ _ q hq ?_)⟩
    · simpa using hX.card_le_of_hull e (hin σ hσ _ e he hef) (hind σ hσ _ e he hef)
    · have hc : (0 : ℝ) < σ.card := by
        exact_mod_cast Finset.card_pos.2 (T.nonempty_of_mem_faces hσ)
      exact congrArg some (hconst σ hσ w (fun _ => (σ.card : ℝ)⁻¹) hw (fun _ _ => inv_pos.2 hc)
        hw1 (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']))
    · exact Finset.card_pos.2 (T.nonempty_of_mem_faces hσ)
    all_goals
      exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a _ => hqσ a)
        (by rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin])
  obtain ⟨P, g, C, hgP, hPT, honto, hC, -⟩ := exists_spaceChart_of_simplicialComplex (c := 0) T hT
    (markLabel μ) (markVolume μ fun _ => [])
    (fun k q W σ hσ hqσ hk hW1 hWpos => htame.isVolume
      (μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)).stratum k q W (fun ω hω hω0 => by
        have hq : Function.Injective q := fun a b e => Finset.injOn_of_card_image_eq
          (show (Finset.univ.image q).card = (Finset.univ : Finset (Fin k)).card by
            rw [← hqσ, hk, Finset.card_univ, Fintype.card_fin])
          (Finset.mem_univ a) (Finset.mem_univ b) e
        obtain ⟨h1, h2⟩ := hin σ hσ k q hq hqσ.symm ω hω hω0
        exact ⟨h1, congrArg some h2⟩) hW1 hWpos)
    hlab
  obtain ⟨Y, κ, ⟨CM, hMin, -⟩, hXY⟩ := hM
  obtain ⟨fM, hfM, hgfM, hlM, hsM, hcM⟩ := C.exists_end hgP hC hgM
    (fun s hs => honto _ (hMT s hs)) CM (Prebordism.hasEnds_cylinder M).injOn_in
    (Prebordism.hasEnds_cylinder M).label_in hMin hXY
    (fun u hu => Prebordism.cone_in_cylinder M hu)
  obtain ⟨Y', κ', ⟨CN, -, hNout⟩, hXY'⟩ := hN
  obtain ⟨fN, hfN, hgfN, hlN, hsN, hcN⟩ := C.exists_end hgP hC hgN
    (fun s hs => honto _ (hNT s hs)) CN (Prebordism.hasEnds_cylinder N).injOn_out
    (Prebordism.hasEnds_cylinder N).label_out hNout hXY'
    (fun u hu => Prebordism.cone_out_cylinder N hu)
  refine ⟨⟨P, fM, fN, hfM, hfN, hlM, hlN, ?_, ?_, hcM, hcN⟩, C, hsM, hsN⟩
  · refine Set.disjoint_left.2 fun i ⟨a, ha, hai⟩ ⟨b, hb, hbi⟩ =>
      Set.disjoint_left.1 hdisj ⟨a, ha, rfl⟩ ⟨b, hb, ?_⟩
    rw [← hgfN b hb, ← hgfM a ha, hai, hbi]
  · intro v hv hvM hvN
    have hvertex : ∀ {M : DefectObj D} {gM : ℕ → Fin 3 → ℝ} {fM : ℕ → ℕ},
        Set.InjOn fM M.complex.vertices → (∀ u ∈ M.complex.vertices, g (fM u) = gM u) →
        (∀ s ∈ M.complex.faces, P.label (s.image fM) = M.complex.label s) →
        v ∉ fM '' M.complex.vertices → g v ∉ gM '' M.complex.vertices := by
      intro M gM fM _ hgf hl hvn ⟨u, hu, he⟩
      have hfu : fM u ∈ P.vertices := by
        show ({fM u} : Finset ℕ) ∈ P.faces
        rw [mem_faces, ← Finset.image_singleton, hl {u} hu]
        exact hu
      exact hvn ⟨u, hu, hgP hfu hv ((hgf u hu).trans he)⟩
    obtain ⟨Q, Z, μ', C', w, qw, hqw, hp, hXZ, hag, hQ⟩ := hmodel (g v)
      (by simpa using hPT {v} hv) (hvertex hfM hgfM hlM hvM) (hvertex hfN hgfN hlN hvN)
    obtain ⟨pv, hpv⟩ : ∃ x : P.Space, x.1 = (Pi.single v 1 : ℕ → ℝ) :=
      ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
        (fun j => by by_cases h : j = v <;> simp [h])
        (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
    have hpg : (C.toHomeomorph pv).1 = g v := (hC pv).trans (evalAt_single_point g pv hpv)
    exact C.isModelledAt_of_chart C' pv hpv qw hqw (hpg.trans hp.symm) (hpg ▸ hXZ)
      (hpg ▸ hag) hQ

end DefectTQFT

end
