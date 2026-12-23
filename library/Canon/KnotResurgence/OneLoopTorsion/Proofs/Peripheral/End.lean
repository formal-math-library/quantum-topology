/-
The ends of the interior of an ideal triangulation at its cusp tori, and their lifts.
-/
import Canon.Hyperbolic.StructureHolonomy
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# Ends at the cusp tori

The collar of a cusp torus without the torus is an end of the interior.  Its loops are, up to the
radial paths, loops of the torus, and in hyperbolic space the deck transformations of a component
of its preimage are the holonomies of loops of the torus.

## Main definitions

* `SpineCalculus.Peripheral.Interior`: the space without the cusp tori.
* `SpineCalculus.Peripheral.endSet`: the end at a cusp.
* `SpineCalculus.Peripheral.push`: the radial path from a point of the surface.

## Main results

* `SpineCalculus.Peripheral.mk_incl_eq`: loops of the end are loops of the torus.
* `SpineCalculus.Peripheral.joinedIn_endSet`: the end is path connected.
* `SpineCalculus.Peripheral.eq_inv_pslIsometry`: deck transformations of a lift of the end.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open Set Topology unitInterval Matrix
open scoped MatrixGroups

namespace SpineCalculus.Peripheral

/-- Paths in a product whose second factor is simply connected are homotopic when their
projections to the first factor are. -/
theorem homotopic_of_fst {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {a b : X × Y} {p q : Path a b}
    (h : (p.map continuous_fst).Homotopic (q.map continuous_fst)) : p.Homotopic q := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  have e : ∀ r : Path (a₁, a₂) (b₁, b₂),
      (r.map continuous_fst).prod (r.map continuous_snd) = r := fun r => by
    ext u <;> rfl
  rw [← e p, ← e q]
  exact Nonempty.map2 Path.Homotopic.prodHomotopy h
    (SimplyConnectedSpace.paths_homotopic _ _)

/-- The image of a composite path, from the images of its parts. -/
theorem apply_trans_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    {a b c : X} {a' b' c' : Y} (p : Path a b) (q : Path b c) (p' : Path a' b') (q' : Path b' c')
    (hp : ∀ u, f (p u) = p' u) (hq : ∀ u, f (q u) = q' u) (u : I) :
    f (p.trans q u) = p'.trans q' u := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

variable (T) in
/-- The space without the cusp tori. -/
abbrev Interior : Type _ :=
  ↥(⋃ h, T.cuspTorus h)ᶜ

/-- The inclusion of the interior. -/
abbrev incl : C(Interior T, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable (hI : ∀ t a, T.ideal t a)

/-- The point at a height over a point of the collar is the point itself. -/
theorem collar_retract {x : M} (hx : x ∈ Set.range (collar hI)) :
    collar hI (⟨retract hI x, retract_mem hI ⟨x, hx⟩⟩, ⟨2 / 3 - level T x, height_mem hI ⟨x, hx⟩⟩) =
      x :=
  congrArg Subtype.val ((collarHomeomorph hI).apply_symm_apply ⟨x, hx⟩)

/-- The point of the interior over a point of the surface at a positive height. -/
def collarPoint (y : T.truncationSurface) (s : Ioo (0 : ℝ) (1 / 6)) : Interior T :=
  ⟨collar hI (y, ⟨s, s.2.1.le, s.2.2⟩), by
    rw [mem_compl_iff, iUnion_cuspTorus hI, collar_mem_surface_iff]
    exact s.2.1.ne'⟩

/-- The level of a point over the surface. -/
theorem level_collarPoint (y : T.truncationSurface) (s : Ioo (0 : ℝ) (1 / 6)) :
    level T (collarPoint hI y s : M) = 2 / 3 - s :=
  level_collar hI _

/-- The projection of a point over the surface. -/
theorem retract_collarPoint (y : T.truncationSurface) (s : Ioo (0 : ℝ) (1 / 6)) :
    retract hI (collarPoint hI y s : M) = y :=
  retract_collar hI _

/-- The **end** at the cusp `h`: the collar of its torus without the torus. -/
def endSet (h : T.Cusp) : Set (Interior T) :=
  {x | (x : M) ∈ Set.range (collar hI) ∧ retract hI x ∈ T.cuspTorus h}

/-- Points over a torus are in its end. -/
theorem collarPoint_mem_endSet {h : T.Cusp} {y : T.truncationSurface} (hy : (y : M) ∈ T.cuspTorus h)
    (s : Ioo (0 : ℝ) (1 / 6)) : collarPoint hI y s ∈ endSet hI h :=
  ⟨⟨_, rfl⟩, by rwa [retract_collarPoint]⟩

/-- A point of an end is over its projection, at a positive height. -/
theorem exists_collarPoint_eq {h : T.Cusp} {x : Interior T} (hx : x ∈ endSet hI h) :
    ∃ (y : T.truncationSurface) (s : Ioo (0 : ℝ) (1 / 6)),
      (y : M) ∈ T.cuspTorus h ∧ collarPoint hI y s = x := by
  obtain ⟨hr, hh⟩ := hx
  have hm := height_mem hI ⟨_, hr⟩
  have hpos : 0 < 2 / 3 - level T (x : M) := by
    refine hm.1.lt_of_ne fun e => x.2
      ((iUnion_cuspTorus hI).symm.subset ((mem_truncationSurface_iff hI).2 ?_))
    linarith
  exact ⟨⟨_, retract_mem hI ⟨_, hr⟩⟩, ⟨_, hpos, hm.2⟩, hh, Subtype.ext (collar_retract hI hr)⟩

/-- An end is open. -/
theorem isOpen_endSet (h : T.Cusp) : IsOpen (endSet hI h) := by
  have hc : IsClosed (⋃ h' : {h' // h' ≠ h}, T.cuspTorus h'.1) :=
    isClosed_iUnion_of_finite fun h' => isClosed_cuspTorus hI h'.1
  have he : endSet hI h = Subtype.val ⁻¹' (Set.range (collar hI) ∩
      retract hI ⁻¹' (⋃ h' : {h' // h' ≠ h}, T.cuspTorus h'.1)ᶜ) := by
    ext x
    refine and_congr_right fun hr => ?_
    simp only [mem_preimage, mem_compl_iff, Set.mem_iUnion, not_exists, Subtype.forall]
    refine ⟨fun hh h' hne => Set.disjoint_left.1 (pairwise_disjoint_cuspTorus hI hne.symm) hh,
      fun hh => ?_⟩
    obtain ⟨h', hh'⟩ := Set.mem_iUnion.1
      ((iUnion_cuspTorus hI).symm.subset (retract_mem hI ⟨_, hr⟩))
    rwa [← of_not_not fun hne => hh h' hne hh']
  rw [he]
  exact ((continuousOn_retract hI).isOpen_inter_preimage (isOpen_range_collar hI)
    hc.isOpen_compl).preimage continuous_subtype_val

/-- The point over the surface depends continuously on the point and the height. -/
theorem continuous_collarPoint :
    Continuous fun p : T.truncationSurface × Ioo (0 : ℝ) (1 / 6) => collarPoint hI p.1 p.2 :=
  Continuous.subtype_mk ((collar hI).continuous.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))) _

/-- An end is path connected. -/
theorem joinedIn_endSet {h : T.Cusp} {x x' : Interior T} (hx : x ∈ endSet hI h)
    (hx' : x' ∈ endSet hI h) : JoinedIn (endSet hI h) x x' := by
  obtain ⟨y, s, hy, rfl⟩ := exists_collarPoint_eq hI hx
  obtain ⟨y', s', hy', rfl⟩ := exists_collarPoint_eq hI hx'
  have hA : T.cuspTorus h ⊆ T.truncationSurface :=
    fun z hz => (iUnion_cuspTorus hI).subset (Set.mem_iUnion.2 ⟨h, hz⟩)
  have hp : IsPathConnected ({z : T.truncationSurface | (z : M) ∈ T.cuspTorus h} ×ˢ
      (Set.univ : Set (Ioo (0 : ℝ) (1 / 6)))) := by
    refine IsPathConnected.prod ?_ ?_
    · exact (isPathConnected_cuspTorus hI h).preimage_coe hA
    · have := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Ioo (0 : ℝ) (1 / 6)).isPathConnected ⟨1 / 12, by norm_num⟩)
      exact isPathConnected_univ
  refine ((hp.joinedIn (y, s) ⟨hy, trivial⟩ (y', s') ⟨hy', trivial⟩).map
    (continuous_collarPoint hI)).mono ?_
  rintro _ ⟨⟨z, r⟩, hz, rfl⟩
  exact collarPoint_mem_endSet hI hz.1 r

/-- The radial line from the bottom of the collar. -/
def radial (y : T.truncationSurface) (s : Ioo (0 : ℝ) (1 / 6)) :
    Path (y, (⟨0, by norm_num⟩ : Ico (0 : ℝ) (1 / 6))) (y, ⟨s, s.2.1.le, s.2.2⟩) where
  toFun u := (y, ⟨u * s, mul_nonneg u.2.1 s.2.1.le,
    lt_of_le_of_lt (mul_le_of_le_one_left s.2.1.le u.2.2) s.2.2⟩)
  continuous_toFun := continuous_const.prodMk
    ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  source' := by simp
  target' := by simp

/-- The **radial path** from a point of the surface into the interior. -/
def push (y : T.truncationSurface) (s : Ioo (0 : ℝ) (1 / 6)) :
    Path (y : M) (collarPoint hI y s : M) where
  toFun u := collar hI (radial y s u)
  continuous_toFun := (collar hI).continuous.comp (radial y s).continuous
  source' := by rw [(radial y s).source, collar_zero]
  target' := by rw [(radial y s).target]; rfl

/-- A loop of the collar is homotopic to the radial conjugate of its projection. -/
theorem mk_incl_eq (y : T.truncationSurface) (s : Ioo (0 : ℝ) (1 / 6))
    (ℓ : Path (collarPoint hI y s) (collarPoint hI y s))
    (hℓ : ∀ u, (ℓ u : M) ∈ Set.range (collar hI)) (η : Path (y : M) y)
    (hη : ∀ u, η u = retract hI (ℓ u)) :
    Path.Homotopic.Quotient.mk (ℓ.map continuous_subtype_val) =
      ((Path.Homotopic.Quotient.mk (push hI y s)).symm.trans
        (Path.Homotopic.Quotient.mk η)).trans (Path.Homotopic.Quotient.mk (push hI y s)) := by
  have : ContractibleSpace (Ico (0 : ℝ) (1 / 6)) :=
    (convex_Ico (0 : ℝ) (1 / 6)).contractibleSpace ⟨0, by norm_num⟩
  have hc : Continuous fun u : I => (ℓ u : M) := continuous_subtype_val.comp ℓ.continuous
  have hr : Continuous fun u : I => retract hI (ℓ u) :=
    (continuousOn_retract hI).comp_continuous hc hℓ
  let ℓp : Path (y, (⟨s, s.2.1.le, s.2.2⟩ : Ico (0 : ℝ) (1 / 6))) (y, ⟨s, s.2.1.le, s.2.2⟩) :=
    { toFun := fun u => (⟨retract hI (ℓ u), retract_mem hI ⟨_, hℓ u⟩⟩,
        ⟨2 / 3 - level T (ℓ u : M), height_mem hI ⟨_, hℓ u⟩⟩)
      continuous_toFun := (hr.subtype_mk _).prodMk
        ((continuous_const.sub ((continuous_level T).comp hc)).subtype_mk _)
      source' := by simp [retract_collarPoint, level_collarPoint]
      target' := by simp [retract_collarPoint, level_collarPoint] }
  let η₀ : Path (y, (⟨0, by norm_num⟩ : Ico (0 : ℝ) (1 / 6))) (y, ⟨0, by norm_num⟩) :=
    { toFun := fun u => (⟨η u, (hη u).symm ▸ retract_mem hI ⟨_, hℓ u⟩⟩, ⟨0, by norm_num⟩)
      continuous_toFun := (η.continuous.subtype_mk _).prodMk continuous_const
      source' := by simp
      target' := by simp }
  have hfst : ((((radial y s).symm.trans η₀).trans (radial y s)).map continuous_fst).Homotopic
      (ℓp.map continuous_fst) := by
    have e1 : (radial y s).map continuous_fst = Path.refl y := Path.ext rfl
    have e2 : η₀.map continuous_fst = ℓp.map continuous_fst :=
      Path.ext (funext fun u => Subtype.ext (hη u))
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, e1, e2, Path.refl_symm]
    exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)
  have h := (homotopic_of_fst hfst).symm.map (collar hI)
  have e3 : ℓp.map (collar hI).continuous = ℓ.map continuous_subtype_val :=
    Path.ext (funext fun u => collar_retract hI (hℓ u))
  have e4 : (((radial y s).symm.trans η₀).trans (radial y s)).map (collar hI).continuous =
      (((push hI y s).symm.trans η).trans (push hI y s)) := by
    have eη : ∀ u, collar hI (η₀ u) = η u := fun u => collar_zero hI ⟨η u, _⟩
    exact Path.ext (funext (apply_trans_eq (collar hI) _ _ _ _
      (apply_trans_eq (collar hI) _ _ _ _ (fun u => rfl) eη) fun u => rfl))
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans]
  exact (congrArg Path.Homotopic.Quotient.mk e3.symm).trans
    ((Path.Homotopic.Quotient.eq.2 h).trans (congrArg Path.Homotopic.Quotient.mk e4))

/-- The reverse of a composite class. -/
theorem quotient_symm_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]

/-- The reverse of a reverse. -/
theorem quotient_symm_symm {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path.Homotopic.Quotient a b) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind
  simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

section Deck

variable (S : CompleteStructure (Interior T))

/-- The class of paths from the base point to a point of the surface, under the projection of a
path of hyperbolic space and down the radial path. -/
def surfacePath {x₀ : Interior T} {q₀ q : UpperHalfSpace} {y : T.truncationSurface}
    {s : Ioo (0 : ℝ) (1 / 6)} (hq₀ : S.proj q₀ = x₀) (hq : S.proj q = collarPoint hI y s)
    (c₀ : Path q₀ q) : Path.Homotopic.Quotient (x₀ : M) y :=
  (Path.Homotopic.Quotient.mk (((c₀.map S.proj_continuous).cast hq₀.symm hq.symm).map
    continuous_subtype_val)).trans (Path.Homotopic.Quotient.mk (push hI y s)).symm

/-- **Deck transformations of a lifted end.** A deck transformation that is joined to the identity
inside the lift of an end is the inverse of the holonomy of the projected loop. -/
theorem eq_inv_pslIsometry {x₀ : Interior T}
    (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    {q₀ : UpperHalfSpace} (hq₀ : S.proj q₀ = x₀)
    (hρ : ∀ γ : Path x₀ x₀,
      pslIsometry (ρ.comp (FundamentalGroup.map incl x₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
      ∀ L : C(I, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = (pslIsometry (ρ.comp (FundamentalGroup.map incl x₀)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀)
    {h : T.Cusp} {y : T.truncationSurface} {s : Ioo (0 : ℝ) (1 / 6)} {q : UpperHalfSpace}
    (hq : S.proj q = collarPoint hI y s) (c₀ : Path q₀ q) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ S.Γ) (L : Path q (g q)) (hL : ∀ u, S.proj (L u) ∈ endSet hI h) :
    ∃ η : Path (y : M) y, (∀ u, η u ∈ T.cuspTorus h) ∧
      (∀ u, η u = retract hI (S.proj (L u) : M)) ∧
      g = (pslIsometry (ρ (FundamentalGroup.fromPath
        (((surfacePath hI S hq₀ hq c₀).trans (Path.Homotopic.Quotient.mk η)).trans
          (surfacePath hI S hq₀ hq c₀).symm))))⁻¹ := by
  have hgq : S.proj (g q) = collarPoint hI y s := (S.proj_apply_of_mem hg q).trans hq
  let ℓ : Path (collarPoint hI y s) (collarPoint hI y s) :=
    (L.map S.proj_continuous).cast hq.symm hgq.symm
  have hℓ : ∀ u, (ℓ u : M) ∈ Set.range (collar hI) := fun u => (hL u).1
  let η : Path (y : M) y :=
    { toFun := fun u => retract hI (ℓ u : M)
      continuous_toFun := (continuousOn_retract hI).comp_continuous
        (continuous_subtype_val.comp ℓ.continuous) hℓ
      source' := by simp [retract_collarPoint]
      target' := by simp [retract_collarPoint] }
  let P : Path x₀ (collarPoint hI y s) := (c₀.map S.proj_continuous).cast hq₀.symm hq.symm
  let γ : Path x₀ x₀ := (P.trans ℓ).trans P.symm
  let L₀ : Path q₀ (g q₀) := (c₀.trans L).trans (c₀.map g.continuous).symm
  have hlift : ∀ u, S.proj (L₀ u) = γ u := fun u => by
    simp only [L₀, γ, ℓ, P, Path.trans_apply, Path.map_coe, Function.comp_apply, Path.cast_coe,
      Path.symm_apply]
    split_ifs <;> first | rfl | exact S.proj_apply_of_mem hg _
  refine ⟨η, fun u => (hL u).2, fun u => rfl, ?_⟩
  obtain ⟨hmem, hend⟩ := hρ γ
  have hone := hend L₀.toContinuousMap L₀.source hlift
  have hLone : L₀.toContinuousMap 1 = g q₀ := L₀.target
  rw [hLone] at hone
  have hcls : (FundamentalGroup.map incl x₀)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (((surfacePath hI S hq₀ hq c₀).trans
        (Path.Homotopic.Quotient.mk η)).trans (surfacePath hI S hq₀ hq c₀).symm) := by
    have e : (FundamentalGroup.map incl x₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)) := rfl
    rw [e]
    simp only [γ, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, mk_incl_eq hI y s ℓ hℓ η fun _ => rfl]
    simp only [surfacePath, P, quotient_symm_trans, quotient_symm_symm,
      Path.Homotopic.Quotient.trans_assoc]
  rw [MonoidHom.comp_apply, hcls] at hmem hone
  set k := pslIsometry (ρ (FundamentalGroup.fromPath
    (((surfacePath hI S hq₀ hq c₀).trans (Path.Homotopic.Quotient.mk η)).trans
      (surfacePath hI S hq₀ hq c₀).symm))) with hk
  have h1 : k * g = 1 := S.free _ (mul_mem hmem hg) q₀ (by
    show k (g q₀) = q₀
    rw [hone, IsometryEquiv.apply_inv_self])
  exact eq_inv_of_mul_eq_one_right h1

end Deck

end SpineCalculus.Peripheral

end
