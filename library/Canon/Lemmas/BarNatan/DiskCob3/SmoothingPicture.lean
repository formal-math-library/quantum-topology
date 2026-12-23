/-
Smoothings as pictures without holes.
-/
import Canon.Lemmas.BarNatan.DiscSystem.SurfaceType
import Canon.Lemmas.BarNatan.DiskCob3.Components
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture
import Canon.Lemmas.BarNatan.Underlying.Parts

/-!
# Smoothings as pictures without holes

## Main definition

* `BarNatan.DiskCob3.Smoothing.picture S`: the smoothing `S`, as a picture without holes.
-/

open Set Metric Topology FurtherNotions

noncomputable section

namespace BarNatan.DiskCob3

/-- A smoothing is locally connected. -/
theorem locallyConnectedSpace_curve {B : Set ℂ} (hB : B.Finite) (S : DiskCob3 B) :
    LocallyConnectedSpace S.curve := by
  have := DiscSystem.locallyConnectedSpace_of_isCobordism hB (isCobordism_curtain S)
  have h : Continuous fun p : EmbeddedCob3.curtain S.curve => (⟨p.1.1, p.2.1⟩ : S.curve) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have h' : Continuous fun z : S.curve =>
      (⟨(z.1, 0), z.2, by simp⟩ : EmbeddedCob3.curtain S.curve) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  exact (IsQuotientMap.of_inverse h' h fun _ => rfl).locallyConnectedSpace

/-- A smoothing meets the circle in its boundary points. -/
theorem Smoothing.mem_curve_of_norm_eq_one {B : Set ℂ} (S : Smoothing B) {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ S.curve ↔ z ∈ B := by
  obtain ⟨r, hr, h⟩ := exists_radial S
  rw [h z (hr.trans_eq hz.symm) hz.le, mem_rays_iff (norm_pos_iff.1 (hz ▸ one_pos)), hz,
    Complex.ofReal_one, div_one]

variable {k : ℕ} (S : Smoothing (circlePoints k))

/-- A smoothing, as a picture without holes. -/
def Smoothing.picture : ArcPicture (Fin 0) (fun i => i.elim0) k where
  toHoledDisc := fullDisc
  angle := Sum.elim (markAngle k) fun y => y.1.elim0
  angle_mem := by
    rintro (q | ⟨i, -⟩)
    exacts [markAngle_mem q, i.elim0]
  angle_outer := strictMono_markAngle k
  angle_hole i := i.elim0
  arcs := pieces S.curve
  finite_arcs := by
    have := locallyConnectedSpace_curve S.finite S
    exact finite_pieces S.isCompact
  disjoint_arcs K hK K' hK' hne := disjoint_left.2 fun _ hx hx' =>
    hne (Underlying.eq_of_mem_pieces hK hK' hx hx')
  closed_or_ends := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [ArcDiagram.circle]
    rcases isJordanCurve_or_isArc S.finite
        (forall_mem_range.2 fun q => Circle.norm_coe _) hz with
      h | ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, -, h, h'⟩
    · exact Or.inl ⟨h.1, fullDisc_inner ▸ h.2⟩
    · refine Or.inr ⟨Sum.inl p, Sum.inl q, ?_⟩
      simp only [Sum.elim_inl, fullDisc_point, fullDisc_inner]
      exact ⟨h, sdiff_subset_iff.2 (h'.trans (union_comm _ _).subset)⟩
  exists_arc := by
    rintro (q | ⟨i, -⟩)
    · simp only [ArcDiagram.circle, Sum.elim_inl, fullDisc_point]
      have h := (S.mem_curve_of_norm_eq_one (Circle.norm_coe (Circle.exp (markAngle k q)))).2
        ⟨q, rfl⟩
      exact ⟨_, ⟨_, h, rfl⟩, mem_connectedComponentIn h⟩
    · exact i.elim0

theorem Smoothing.sUnion_picture : ⋃₀ S.picture.arcs = S.curve :=
  Subset.antisymm (sUnion_subset fun _ => subset_of_mem_pieces)
    fun _ hz => ⟨_, ⟨_, hz, rfl⟩, mem_connectedComponentIn hz⟩

theorem Smoothing.mark_picture (q : Fin k) :
    S.picture.mark (Sum.inl q) = Circle.exp (markAngle k q) :=
  fullDisc_point _

end BarNatan.DiskCob3

end
