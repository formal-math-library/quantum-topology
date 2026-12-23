/-
Curve systems, links and unfoldings carried by maps of a manifold that are embeddings near them.
-/
import Canon.Clasper.Vassiliev
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Curve systems under maps that are embeddings near them

Surgery on a tree clasper is a map `g` of the manifold that is an orientation preserving embedding
of an open set containing the curves and is the identity near the boundary.  Such a map carries
links to links and unfoldings to unfoldings.  Supported isotopies are maps of this kind, and they
carry a link to an equivalent one.

The class of a curve system is the class of the link with these curves, or zero if there is none,
so that signed sums over the vertices of a cube make sense for every family of curve systems.

## Main results

* `Clasper.TreeSurgery.exists_link_comp`, `Clasper.TreeSurgery.isUnfolding_comp`: images.
* `Clasper.SupportedIsotopy.preservesAt`: a supported isotopy preserves orientation.
* `Clasper.TreeSurgery.classOfCurves_comp`: it does not change the classes.
* `Clasper.TreeSurgery.sum_mem_vassilievFiltration`: the signed sum of the classes of the
  resolutions of an unfolding lies in the filtration.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {a c k : ℕ} {P : Fin a × Bool → M}

/-! ### Velocities and frames -/

/-- The velocity of the image of a curve system is the image of the velocity. -/
theorem velocity_comp {g : M → M} {S : CurveParam a c → M} (x : CurveParam a c) {p : M}
    (hp : S x = p) (hg : MDifferentiableAt I I g p)
    (ha : ∀ i t, MDifferentiableAt (𝓡∂ 1) I (fun t => S (Sum.inl (i, t))) t)
    (hc : ∀ j s, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => S (Sum.inr (j, s))) s) :
    velocity I (g ∘ S) x = mfderiv I I g p (velocity I S x : E) := by
  subst hp
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact mfderiv_comp_apply (f := fun t => S (Sum.inl (i, t))) (g := g) t hg (ha i t) 1
  · exact mfderiv_comp_apply (f := fun s => S (Sum.inr (j, s))) (g := g) s hg (hc j s) (1 : ℝ)

/-- The drift of the image of a family is the image of the drift. -/
theorem drift_comp {g : M → M} {F : (Fin k → ℝ) → CurveParam a c → M} {u : Fin k → ℝ}
    {l : Fin k} {x : CurveParam a c} {p : M} (hp : F u x = p) (hg : MDifferentiableAt I I g p)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => F (update u l s) x) (u l)) :
    drift I (fun u => g ∘ F u) u l x = mfderiv I I g p (drift I F u l x : E) := by
  have e : F (update u l (u l)) x = p := by rw [update_eq_self, hp]
  subst e
  exact mfderiv_comp_apply (f := fun s => F (update u l s) x) (g := g) (u l) hg hF (1 : ℝ)

/-- A map preserving orientation at a point carries a positive frame to a positive frame. -/
theorem IsPositiveFrame.map [IsManifold I 1 M] {o : Manifold.Orientation I M} {g : M → M}
    {p : M} {v w : Fin 3 → E} (h : IsPositiveFrame o p v) (hg : o.PreservesAt o g p)
    (hw : ∀ i, w i = mfderiv I I g p (v i : E)) : IsPositiveFrame o (g p) w := by
  obtain ⟨h3, b, hb, hbo⟩ := h
  obtain ⟨A, hA, hAo⟩ := hg
  refine ⟨h3, b.map A, fun i => ?_, ?_⟩
  · rw [Basis.map_apply, hA, hb, hw]
  · rw [← hAo, ← hbo, Basis.orientation_map]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm

namespace SupportedIsotopy

variable (ψ : SupportedIsotopy I M)

/-- Near a boundary point every map of a supported isotopy is the identity. -/
theorem eventuallyEq_id [T2Space M] (t : ℝ) {x : M} (hx : x ∈ I.boundary M) :
    ψ.toFun t =ᶠ[𝓝 x] id := by
  refine eventually_of_mem (ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds fun h => ?_)
    fun y hy => ψ.fixed t y hy
  exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
    ⟨ψ.support_subset_interior h, hx⟩

/-- Each map of a supported isotopy has bijective differentials. -/
theorem bijective_mfderiv (t : ℝ) (x : M) : Bijective (mfderiv I I (ψ.toFun t) x) :=
  ((ψ.diffeo t).mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- Read in fixed charts, the differential at a point varies continuously with the time. -/
theorem continuousAt_mfderiv [IsManifold I 1 M] (t₀ : ℝ) (x : M) :
    ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => x) (fun s => ψ.toFun s x)
        (fun s => mfderiv I I (ψ.toFun s) x) t₀) t₀ := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (uncurry ψ.toFun) (t₀, x) :=
    (ψ.contMDiff_toFun.contMDiffAt (x := (t₀, x))).of_le (by simp)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I 0 (fun _ : ℝ => x) t₀ := contMDiffAt_const
  exact (ContMDiffAt.mfderiv ψ.toFun (fun _ : ℝ => x) h1 h2 le_rfl).continuousAt

/-- A supported isotopy preserves orientation at every time. -/
theorem preservesAt [IsManifold I 1 M] [FiniteDimensional ℝ E] (o : Manifold.Orientation I M)
    (t : ℝ) (x : M) : o.PreservesAt o (ψ.toFun t) x := by
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have key : ∀ (o' : Manifold.Orientation I M) (t₀ : ℝ), o.PreservesAt o' (ψ.toFun t₀) x →
      ∀ᶠ s in 𝓝 t₀, o.PreservesAt o' (ψ.toFun s) x := by
    intro o' t₀ h
    set y₀ := ψ.toFun t₀ x
    have hc : Continuous fun s => ψ.toFun s x :=
      ψ.contMDiff_toFun.continuous.comp (continuous_id.prodMk continuous_const)
    have hD := ψ.continuousAt_mfderiv t₀ x
    have hy₀ : y₀ ∈ (chartAt H y₀).source := mem_chart_source H y₀
    have hD₀ : inTangentCoordinates I I (fun _ : ℝ => x) (fun s => ψ.toFun s x)
        (fun s => mfderiv I I (ψ.toFun s) x) t₀ t₀ = mfderiv I I (ψ.toFun t₀) x := by
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x)
        (fun s => ψ.toFun s x) (fun s => mfderiv I I (ψ.toFun s) x) (x₀ := t₀) (x := t₀)
        (mem_chart_source H x) hy₀
      refine key.trans ?_
      ext v
      have h1 : tangentCoordChange I x x x v = v := tangentCoordChange_self hx
      have h2 : ∀ u, tangentCoordChange I y₀ y₀ y₀ u = u := fun u =>
        tangentCoordChange_self (mem_extChartAt_source y₀)
      exact (h2 _).trans (congrArg (mfderiv I I (ψ.toFun t₀) x) h1)
    have h3 : ∀ᶠ s in 𝓝 t₀, Manifold.CarriesOrientation (E := E) (E' := E) (o.toFun x)
        (o'.toFun y₀) (inTangentCoordinates I I (fun _ : ℝ => x) (fun s => ψ.toFun s x)
          (fun s => mfderiv I I (ψ.toFun s) x) t₀ s) := by
      refine hD.eventually ?_
      rw [hD₀]
      exact Manifold.CarriesOrientation.eventually h
    filter_upwards [h3, hc.continuousAt.eventually ((chartAt H y₀).open_source.mem_nhds hy₀),
      hc.continuousAt.eventually (o'.locally_const y₀)] with s hs hsrc ⟨B, hB, hBo⟩
    refine Manifold.CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B
      (by rw [_root_.Orientation.map_refl]; rfl) hBo hs fun v => ?_
    have e := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x) (fun s => ψ.toFun s x)
      (fun s => mfderiv I I (ψ.toFun s) x) (x₀ := t₀) (x := s) (mem_chart_source H x) hsrc
    have h1 : tangentCoordChange I x x x v = v := tangentCoordChange_self hx
    refine Eq.trans ?_ (hB (mfderiv I I (ψ.toFun s) x v)).symm
    exact (congrArg (fun L : E →L[ℝ] E => L v) e).trans
      (congrArg (fun u => tangentCoordChange I (ψ.toFun s x) y₀ (ψ.toFun s x)
        (mfderiv I I (ψ.toFun s) x u)) h1)
  have hclopen : IsClopen {s | o.PreservesAt o (ψ.toFun s) x} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_),
      isOpen_iff_mem_nhds.2 fun s hs => key o s hs⟩
    filter_upwards [key (-o) s ((o.preservesAt_or_neg o (ψ.bijective_mfderiv s x)).resolve_left hs)]
      with r hr h
    exact h.not_neg hr
  have h0 : (0 : ℝ) ∈ {s | o.PreservesAt o (ψ.toFun s) x} := by
    have e : ψ.toFun 0 = id := funext ψ.map_zero
    show o.PreservesAt o (ψ.toFun 0) x
    rw [e]
    exact o.preservesAt_id x
  exact (hclopen.eq_univ ⟨0, h0⟩).ge (mem_univ t)

end SupportedIsotopy

namespace TreeSurgery

section Image

variable {g : M → M} {U : Set M}

/-- A map with surjective differentials that is the identity near the boundary respects the
boundary. -/
theorem mem_boundary_iff (hU : IsOpen U) (hg : ContMDiffOn I I ∞ g U)
    (hbij : ∀ p ∈ U, Bijective (mfderiv I I g p))
    (hfix : ∀ p ∈ U, p ∈ I.boundary M → g =ᶠ[𝓝 p] id) {p : M} (hp : p ∈ U) :
    g p ∈ I.boundary M ↔ p ∈ I.boundary M := by
  refine ⟨fun h => by_contra fun hb => ?_, fun h => by rwa [(hfix p hp h).self_of_nhds]⟩
  have hi : p ∈ I.interior M := by rwa [← ModelWithCorners.compl_boundary]
  exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
    ⟨((hg.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
      ).isInteriorPoint_of_surjective_mfderiv (hbij p hp).2 hi, h⟩

/-- The image of a proper immersed curve system is a proper immersed curve system. -/
theorem isProper_comp (hU : IsOpen U) (hg : ContMDiffOn I I ∞ g U)
    (hbij : ∀ p ∈ U, Bijective (mfderiv I I g p))
    (hfix : ∀ p ∈ U, p ∈ I.boundary M → g =ᶠ[𝓝 p] id) {S : CurveParam a c → M}
    (hS : IsProper I S) (ha : ∀ i, Continuous fun t : Icc (0 : ℝ) 1 => S (Sum.inl (i, t)))
    (hSU : ∀ x, S x ∈ U) : IsProper I (g ∘ S) := by
  refine ⟨fun i t => (mem_boundary_iff hU hg hbij hfix (hSU _)).trans (hS.1 i t), fun i t ht => ?_,
    fun j s => ?_⟩
  · obtain ⟨f, hf, hf0, hfd⟩ := hS.2.1 i t ht
    refine ⟨f, hf, hf0, ?_⟩
    have hev : (fun s => f (g (S (Sum.inl (i, s))))) =ᶠ[𝓝 t] fun s => f (S (Sum.inl (i, s))) := by
      filter_upwards [(ha i).continuousAt.eventually (hfix _ (hSU _) ((hS.1 i t).2 ht))] with s hs
      simp only [id] at hs
      rw [hs]
    rw [Function.comp_def, hev.mfderiv_eq]
    exact hfd
  · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, comp_apply,
      mem_boundary_iff hU hg hbij hfix (hSU _), ← mem_compl_iff, ModelWithCorners.compl_boundary]
    exact hS.2.2 j s

/-- **The image of a link** under a map that embeds an open set containing it and is the identity
near the boundary is the curve system of a link. -/
theorem exists_link_comp [IsManifold I ∞ M] [T2Space M] (γ : Link I M P c) (hU : IsOpen U)
    (hg : ContMDiffOn I I ∞ g U) (hinj : InjOn g U)
    (hbij : ∀ p ∈ U, Bijective (mfderiv I I g p))
    (hfix : ∀ p ∈ U, p ∈ I.boundary M → g =ᶠ[𝓝 p] id) (hγ : ∀ x, γ.curves x ∈ U) :
    ∃ γ' : Link I M P c, γ'.curves = g ∘ γ.curves := by
  refine Link.exists_curves_eq (fun i => hg.comp_contMDiff (γ.arc_contMDiff i) fun t => hγ _)
    (fun j => hg.comp_contMDiff (γ.toLink.contMDiff j) fun s => hγ (Sum.inr (j, s))) (fun x h => ?_)
    (isProper_comp hU hg hbij hfix γ.isProper_curves (fun i => γ.continuous_arc i) hγ)
    (fun x y => (hinj.eq_iff (hγ x) (hγ y)).trans γ.curves_eq_iff) fun i => ⟨?_, ?_⟩
  · rw [velocity_comp x rfl ((hg.contMDiffAt (hU.mem_nhds (hγ x))).mdifferentiableAt (by simp))
      (fun i t => (γ.arc_contMDiff i).mdifferentiableAt (by simp))
      (fun j s => (γ.toLink.contMDiff j).mdifferentiableAt (by simp))] at h
    exact γ.velocity_curves_ne_zero x ((hbij _ (hγ x)).1 (h.trans (map_zero _).symm))
  · rw [comp_apply, Link.curves_inl]
    exact (hfix _ (hγ (Sum.inl (i, 0))) ((γ.arc_mem_boundary_iff i _).2
      (Or.inl rfl))).self_of_nhds.trans (γ.arc_zero i)
  · rw [comp_apply, Link.curves_inl]
    exact (hfix _ (hγ (Sum.inl (i, 1))) ((γ.arc_mem_boundary_iff i _).2
      (Or.inr rfl))).self_of_nhds.trans (γ.arc_one i)

/-- **The image of an unfolding** under a map that is an orientation preserving embedding of an
open set containing all its members and is the identity near the boundary is an unfolding. -/
theorem isUnfolding_comp [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (hF : Link.vassilievFiltration.IsUnfolding o F A B) (hU : IsOpen U)
    (hg : ContMDiffOn I I ∞ g U) (hinj : InjOn g U) (hor : ∀ p ∈ U, o.PreservesAt o g p)
    (hfix : ∀ p ∈ U, p ∈ I.boundary M → g =ᶠ[𝓝 p] id) (hFU : ∀ u x, F u x ∈ U) :
    Link.vassilievFiltration.IsUnfolding o (fun u => g ∘ F u) A B := by
  have hbij : ∀ p ∈ U, Bijective (mfderiv I I g p) := fun p hp => by
    obtain ⟨e, he, -⟩ := hor p hp
    exact funext he ▸ e.bijective
  have hgd : ∀ p ∈ U, MDifferentiableAt I I g p := fun p hp =>
    (hg.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have ha : ∀ u i, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => F u (Sum.inl (i, t)) :=
    fun u i => (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id)
  have hc : ∀ u j, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => F u (Sum.inr (j, s)) :=
    fun u j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)
  have hupd : ∀ (u : Fin k → ℝ) (l : Fin k) x,
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => F (update u l s) x) (u l) := by
    intro u l x
    have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (update u l) :=
      (contDiff_update ∞ u l).contMDiff
    rcases x with ⟨i, t⟩ | ⟨j, s⟩
    · exact ((hF.1 i).comp (hu.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    · exact ((hF.2.1 j).comp (hu.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hv : ∀ u x {p}, F u x = p → velocity I (g ∘ F u) x = mfderiv I I g p
      (velocity I (F u) x : E) := fun u x p hp =>
    velocity_comp x hp (hgd p (hp ▸ hFU u x))
      (fun i t => (ha u i).mdifferentiableAt (by simp))
      fun j s => (hc u j).mdifferentiableAt (by simp)
  refine ⟨fun i => hg.comp_contMDiff (hF.1 i) fun q => hFU _ _,
    fun j => hg.comp_contMDiff (hF.2.1 j) fun q => hFU _ _, fun u => ?_⟩
  obtain ⟨hvel, hproper, hends, hinj', hframe⟩ := hF.2.2 u
  refine ⟨fun x h => ?_,
    isProper_comp hU hg hbij hfix hproper (fun i => (ha u i).continuous) (hFU u),
    fun i => ⟨congrArg g (hends i).1, congrArg g (hends i).2⟩,
    fun x y => (hinj.eq_iff (hFU u x) (hFU u y)).trans (hinj' x y), fun l hl => ?_⟩
  · rw [hv u x rfl] at h
    exact hvel x ((hbij _ (hFU u x)).1 (h.trans (map_zero _).symm))
  · have hAB : F u (B l) = F u (A l) :=
      ((hinj' _ _).2 (Or.inr ⟨l, hl, Or.inr ⟨SameParam.refl _, SameParam.refl _⟩⟩))
    refine (hframe l hl).map (hor _ (hFU u _)) fun i => ?_
    fin_cases i
    · exact hv u _ rfl
    · exact hv u _ hAB
    · show drift I (fun u => g ∘ F u) u l (A l) - drift I (fun u => g ∘ F u) u l (B l) = _
      rw [drift_comp rfl (hgd _ (hFU u _)) (hupd u l _),
        drift_comp hAB (hgd _ (hFU u _)) (hupd u l _)]
      exact (map_sub (mfderiv I I g (F u (A l))) _ _).symm

end Image

/-! ### Classes of curve systems -/

variable (I P) in
/-- The class of the link whose curves form the given system, and zero if there is no such
link. -/
def classOfCurves (S : CurveParam a c → M) :
    FreeAbelianGroup (Quot (Link.Equivalent (I := I) (M := M) (P := P) (c := c))) :=
  open Classical in
  if h : ∃ γ : Link I M P c, γ.curves = S then FreeAbelianGroup.of (Quot.mk _ h.choose) else 0

/-- The class of the curves of a link is the class of the link. -/
@[simp] theorem classOfCurves_curves (γ : Link I M P c) :
    classOfCurves I P γ.curves = FreeAbelianGroup.of (Quot.mk _ γ) := by
  have h : ∃ γ' : Link I M P c, γ'.curves = γ.curves := ⟨γ, rfl⟩
  rw [classOfCurves, dif_pos h, Link.curves_injective h.choose_spec]

/-- A supported isotopy carries a link to an equivalent link. -/
theorem equivalent_of_curves_eq_comp (ψ : SupportedIsotopy I M) {γ γ' : Link I M P c}
    (h : γ'.curves = ψ.toFun 1 ∘ γ.curves) : γ.Equivalent γ' :=
  ⟨ψ.diffeo, ψ.contMDiff_toFun, ψ.diffeo_zero,
    fun t e => ψ.fixed_of_mem_boundary t (γ.pattern_mem_boundary e),
    fun i => ⟨Diffeomorph.refl _ _ _, rfl, fun t => congrFun h (Sum.inl (i, t))⟩,
    fun j => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun s => congrFun h (Sum.inr (j, s))⟩⟩

/-- The image of a link under a map of a supported isotopy is a link. -/
theorem exists_link_supportedIsotopy [IsManifold I ∞ M] [T2Space M] (ψ : SupportedIsotopy I M)
    (t : ℝ) (γ : Link I M P c) : ∃ γ' : Link I M P c, γ'.curves = ψ.toFun t ∘ γ.curves :=
  exists_link_comp γ isOpen_univ (ψ.contMDiff t).contMDiffOn
    (LeftInverse.injective (ψ.left_inv t)).injOn (fun p _ => ψ.bijective_mfderiv t p)
    (fun _ _ hp => ψ.eventuallyEq_id t hp) fun _ => mem_univ _

/-- A supported isotopy does not change the class of a curve system. -/
theorem classOfCurves_comp [IsManifold I ∞ M] [T2Space M] (ψ : SupportedIsotopy I M)
    (S : CurveParam a c → M) :
    classOfCurves I P (ψ.toFun 1 ∘ S) = classOfCurves I P S := by
  by_cases h : ∃ γ : Link I M P c, γ.curves = S
  · obtain ⟨γ, rfl⟩ := h
    obtain ⟨γ', hγ'⟩ := exists_link_supportedIsotopy ψ 1 γ
    rw [← hγ', classOfCurves_curves, classOfCurves_curves]
    exact congrArg _ (Quot.sound (equivalent_of_curves_eq_comp ψ hγ')).symm
  · have h' : ¬ ∃ γ : Link I M P c, γ.curves = ψ.toFun 1 ∘ S := by
      rintro ⟨γ, hγ⟩
      obtain ⟨γ', hγ'⟩ := exists_link_supportedIsotopy ψ.symm 1 γ
      exact h ⟨γ', hγ'.trans (by rw [hγ]; exact funext fun x => ψ.left_inv 1 (S x))⟩
    rw [classOfCurves, dif_neg h', classOfCurves, dif_neg h]

/-! ### Signed sums over the resolutions -/

/-- The vertex of the cube `[-1, 1]^k` with the given signs. -/
def corner (ε : Fin k → Bool) (l : Fin k) : ℝ := if ε l then 1 else -1

/-- No coordinate of a vertex of the cube vanishes. -/
theorem corner_ne_zero (ε : Fin k → Bool) (l : Fin k) : corner ε l ≠ 0 := by
  rw [corner]
  split_ifs <;> norm_num

/-- The sign of a vertex of the cube: negative when an odd number of its coordinates are
negative. -/
def cornerSign (ε : Fin k → Bool) : ℤ := ∏ l, if ε l then (1 : ℤ) else -1

/-- The signed sum of a function of curve systems over the members of a family at the vertices
of the cube. -/
def cornerSum {G : Type*} [AddCommGroup G] (h : (CurveParam a c → M) → G)
    (F : (Fin k → ℝ) → CurveParam a c → M) : G :=
  ∑ ε : Fin k → Bool, cornerSign ε • h (F (corner ε))

omit [TopologicalSpace M] in
/-- The signed sum of a difference is the difference of the signed sums. -/
theorem cornerSum_sub {G : Type*} [AddCommGroup G] (h h' : (CurveParam a c → M) → G)
    (F : (Fin k → ℝ) → CurveParam a c → M) :
    cornerSum (fun S => h S - h' S) F = cornerSum h F - cornerSum h' F := by
  simp only [cornerSum, smul_sub, Finset.sum_sub_distrib]

section Unfolding

variable [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}

/-- The members of an unfolding off the walls are links of the pattern of every link homotopic
to its centre. -/
theorem exists_link_of_isUnfolding [IsManifold I ∞ M] [T2Space M]
    (hF : Link.vassilievFiltration.IsUnfolding o F A B) {γ₀ : Link I M P c}
    (h0 : CurveHomotopic (F 0) γ₀.curves) {u : Fin k → ℝ} (hu : ∀ l, u l ≠ 0) :
    ∃ γ : Link I M P c, γ.curves = F u := by
  obtain ⟨hvel, hproper, hends, hinj, -⟩ := hF.2.2 u
  refine Link.exists_curves_eq (fun i => (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id))
    (fun j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)) hvel hproper
    (fun x y => (hinj x y).trans (or_iff_left fun ⟨l, hl, _⟩ => hu l hl)) fun i => ⟨?_, ?_⟩
  · rw [(hends i).1, ← h0.apply_inl_zero i]
    exact γ₀.arc_zero i
  · rw [(hends i).2, ← h0.apply_inl_one i]
    exact γ₀.arc_one i

/-- The members of an unfolding are homotopic to the singular link in its centre. -/
theorem curveHomotopic_of_isUnfolding (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (u : Fin k → ℝ) : CurveHomotopic (F 0) (F u) :=
  curveHomotopic_of_family
    (continuous_prod_curveParam (fun i => (hF.1 i).continuous) fun j => (hF.2.1 j).continuous)
    (fun u => (hF.2.2 u).2.2.1) (fun u x y h => ((hF.2.2 u).2.2.2.1 x y).2 (Or.inl h)) u

/-- **The signed sum of the classes of the resolutions of an unfolding lies in the
filtration.** -/
theorem sum_mem_vassilievFiltration [IsManifold I ∞ M] [T2Space M]
    (hF : Link.vassilievFiltration.IsUnfolding o F A B) {γ₀ : Link I M P c}
    (h0 : CurveHomotopic (F 0) γ₀.curves) :
    cornerSum (classOfCurves I P) F ∈ Link.vassilievFiltration o γ₀ k := by
  choose R hR using fun ε => exists_link_of_isUnfolding hF h0 (corner_ne_zero ε)
  refine AddSubgroup.subset_closure ⟨F, A, B, R, hF, h0, hR, ?_⟩
  simp only [cornerSum, ← hR, classOfCurves_curves]
  rfl

end Unfolding

/-- The constant family of a link is an unfolding without double points. -/
theorem isUnfolding_const [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (γ : Link I M P c) :
    Link.vassilievFiltration.IsUnfolding o (fun _ : Fin 0 → ℝ => γ.curves) Fin.elim0 Fin.elim0 := by
  refine ⟨fun i => (γ.arc_contMDiff i).comp contMDiff_snd,
    fun j => (γ.toLink.contMDiff j).comp contMDiff_snd, fun u => ⟨γ.velocity_curves_ne_zero,
      γ.isProper_curves, fun i => ⟨rfl, rfl⟩, fun x y => ?_, fun l => l.elim0⟩⟩
  exact γ.curves_eq_iff.trans (or_iff_left fun ⟨l, _⟩ => l.elim0).symm

/-- The filtration based at homotopic links is the same. -/
theorem vassilievFiltration_le [IsManifold I 1 M] (o : Manifold.Orientation I M)
    {γ₀ γ₀' : Link I M P c} (h : CurveHomotopic γ₀.curves γ₀'.curves) (n : ℕ) :
    Link.vassilievFiltration o γ₀ n ≤ Link.vassilievFiltration o γ₀' n := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
  exact AddSubgroup.subset_closure ⟨F, A, B, R, hF, h0.trans h, hR, rfl⟩

end TreeSurgery

end Clasper
