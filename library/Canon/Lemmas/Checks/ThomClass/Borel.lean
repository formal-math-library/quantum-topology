/-
Charts of a map of Borel constructions, and linear automorphisms on relative classes.
-/
import Canon.AlgebraicTopology.EquivariantEulerClass
import Canon.Lemmas.Checks.ThomClass.Frames
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Charts of a map of Borel constructions

A product chart of an equivariant map `W → X` gives product charts of `EG ×_G W → EG ×_G X`.  A
linear automorphism of a complex vector space fixes every class relative to the vectors other than
zero, as these automorphisms form a path-connected group.

## Main definitions

* `Checks.ThomClass.Chart.borel`: the chart of Borel constructions of a chart.

## Main results

* `Checks.ThomClass.map_linear`: linear automorphisms fix the relative classes.
-/

open AlgebraicTopology BorelChart Bundle MilnorJoin MulAction Set Topology TopologicalSpace

namespace Checks.ThomClass

section Linear

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The scalars at which the segment from the identity to a map is not injective are finite. -/
theorem finite_not_injective_lineMap (L : V →L[ℂ] V) :
    {s | ∃ v : V, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • L v = 0}.Finite := by
  refine (((Module.End.finite_hasEigenvalue L.toLinearMap).image
    fun μ : ℂ => (1 - μ)⁻¹).insert 0).subset ?_
  rintro s ⟨v, hv, hsv⟩
  rcases eq_or_ne s 0 with rfl | hs
  · exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨(s - 1) / s, ?_, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
    have h : s • L v = (s - 1) • v := by
      rw [← sub_eq_zero, ← hsv, sub_smul, sub_smul, one_smul]
      abel
    change L v = ((s - 1) / s) • v
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · field_simp
    ring

/-- **A linear automorphism fixes every class relative to the vectors other than zero.** -/
theorem map_linear {R : Type} [CommRing R] {m : ℕ} {L : V →L[ℂ] V} (hL : Function.Injective L)
    (h : MapsTo (L : C(V, V)) {0}ᶜ {0}ᶜ) (g : relativeCohomology R V R ({0}ᶜ : Set V) m) :
    relativeCohomology.map R R m (L : C(V, V)) h g = g := by
  set bad := {s | ∃ v : V, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • L v = 0}
  have hpc : IsPathConnected badᶜ :=
    (finite_not_injective_lineMap L).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 (fun ⟨v, hv, hsv⟩ => hv (hL (by simpa using hsv)))
    0 (fun ⟨v, hv, hsv⟩ => hv (by simpa using hsv))
  refine (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R R m
    (g := ContinuousMap.id V) h (mapsTo_id _)
    ⟨fun q => (1 - γ q.1) • q.2 + γ q.1 • L q.2, by fun_prop⟩
    (fun z => by simp) (fun z => by simp) (fun t _ hz hq => hγ t ⟨_, hz, hq⟩)) _).trans ?_
  exact LinearMap.congr_fun (relativeCohomology.map_id R R _ m (mapsTo_id _)) _

end Linear

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X W F : Type}
  [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace F] [MulAction G X] [MulAction G W]
  [ContinuousSMul G X] [ContinuousSMul G W] {q : C(W, X)} {D : Set W} {S : Set F} {T : Set X}

variable (G) in
/-- The part of the Borel construction over a domain of `BG` with its coordinate in a subset. -/
def chartDomain (i : ℕ) (T : Set X) : Set (borelSpace G X) :=
  {y | ∃ h : BorelConstruction.proj y ∈ domain G i, fibreCoord i ⟨y, h⟩ ∈ T}

/-- The domains are open. -/
theorem isOpen_chartDomain (i : ℕ) (hT : IsOpen T) : IsOpen (chartDomain G i T) := by
  have h : IsOpen ((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i) :=
    (isOpen_domain i).preimage BorelChart.continuous_proj
  have e : chartDomain G i T = Subtype.val '' (fibreCoord i ⁻¹' T) := by
    ext y
    exact ⟨fun ⟨hy, hk⟩ => ⟨⟨y, hy⟩, hk, rfl⟩, by rintro ⟨⟨y, hy⟩, hk, rfl⟩; exact ⟨hy, hk⟩⟩
  rw [e]
  exact h.isOpenMap_subtype_val _ (hT.preimage (continuous_fibreCoord i))

variable (hq : ∀ (g : G) w, q (g • w) = g • q w)

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G W] in
/-- A point over a domain lies over the domain of the base. -/
theorem proj_mem_of_mapSpace {i : ℕ} {w : borelSpace G W}
    (hw : mapSpace q hq w ∈ chartDomain G i T) : BorelConstruction.proj w ∈ domain G i :=
  proj_mapSpace q hq w ▸ hw.1

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G W] in
/-- The image of the coordinate of a point is the coordinate of its image. -/
theorem apply_fibreCoord {i : ℕ} {w : borelSpace G W}
    (hw : mapSpace q hq w ∈ chartDomain G i T) :
    q (fibreCoord i ⟨w, proj_mem_of_mapSpace hq hw⟩) = fibreCoord i ⟨mapSpace q hq w, hw.1⟩ := by
  obtain ⟨e, x, rfl⟩ := exists_mk w
  have he : e.weight i ≠ 0 := proj_mem_domain_iff.1 (proj_mem_of_mapSpace hq hw)
  exact (congrArg q (fibreCoord_mk he x)).trans ((hq _ _).trans (fibreCoord_mk he (q x)).symm)

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G W] in
/-- The image of the coordinate lies in the subset. -/
theorem apply_fibreCoord_mem {i : ℕ} {w : borelSpace G W}
    (hw : mapSpace q hq w ∈ chartDomain G i T) :
    q (fibreCoord i ⟨w, proj_mem_of_mapSpace hq hw⟩) ∈ T := by
  rw [apply_fibreCoord hq hw]
  exact hw.2

/-- The chart of Borel constructions of a chart of an equivariant map. -/
noncomputable def Chart.borel (χ : Chart q D S T) (hD : ∀ (g : G) w, g • w ∈ D ↔ w ∈ D) (i : ℕ) :
    Chart (mapSpace q hq) (subset D) S (chartDomain G i T) where
  toHomeomorph :=
    { toFun p := ⟨BorelConstruction.mk (normalRep i ⟨_, p.1.2.1⟩)
          (χ.toHomeomorph (⟨fibreCoord i ⟨p.1.1, p.1.2.1⟩, p.1.2.2⟩, p.2)).1, by
        rw [mem_preimage, mapSpace_mk, χ.proj_apply, mk_normalRep_fibreCoord ⟨p.1.1, p.1.2.1⟩]
        exact p.1.2⟩
      invFun w := (⟨mapSpace q hq w.1, w.2⟩,
        (χ.toHomeomorph.symm ⟨fibreCoord i ⟨w.1, proj_mem_of_mapSpace hq w.2⟩,
          apply_fibreCoord_mem hq w.2⟩).2)
      left_inv p := by
        obtain ⟨⟨y, hy⟩, z⟩ := p
        refine Prod.ext (Subtype.ext ?_) ?_
        · change mapSpace q hq (BorelConstruction.mk _ _) = y
          rw [mapSpace_mk, χ.proj_apply, mk_normalRep_fibreCoord ⟨y, hy.1⟩]
        · change (χ.toHomeomorph.symm ⟨fibreCoord i ⟨BorelConstruction.mk _ _, _⟩, _⟩).2 = z
          simp only [fibreCoord_mk_normalRep, Subtype.coe_eta, Homeomorph.symm_apply_apply]
      right_inv w := by
        obtain ⟨w, hw⟩ := w
        refine Subtype.ext ?_
        have h2 := χ.toHomeomorph.apply_symm_apply
          ⟨fibreCoord i ⟨w, proj_mem_of_mapSpace hq hw⟩, apply_fibreCoord_mem hq hw⟩
        have h3 : (χ.toHomeomorph.symm ⟨fibreCoord i ⟨w, proj_mem_of_mapSpace hq hw⟩,
            apply_fibreCoord_mem hq hw⟩).1 = ⟨fibreCoord i ⟨mapSpace q hq w, hw.1⟩, hw.2⟩ :=
          Subtype.ext (((χ.proj_apply _).symm.trans (congrArg (fun t => q t.1) h2)).trans
            (apply_fibreCoord hq hw))
        change BorelConstruction.mk (normalRep i ⟨BorelConstruction.proj (mapSpace q hq w), _⟩)
          (χ.toHomeomorph (⟨fibreCoord i ⟨mapSpace q hq w, _⟩, _⟩, _)).1 = w
        rw [← h3, Prod.mk.eta, h2]
        simp only [proj_mapSpace]
        exact mk_normalRep_fibreCoord (X := W) ⟨w, proj_mem_of_mapSpace hq hw⟩
      continuous_toFun := by
        refine (continuous_mk.comp (Continuous.prodMk ?_ ?_)).subtype_mk _
        · exact (continuous_normalRep i).comp ((BorelChart.continuous_proj.comp
            (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
        · exact continuous_subtype_val.comp (χ.toHomeomorph.continuous.comp
            ((((continuous_fibreCoord i).comp ((continuous_subtype_val.comp
              continuous_fst).subtype_mk _)).subtype_mk _).prodMk continuous_snd))
      continuous_invFun := by
        refine (((mapSpace q hq).continuous.comp continuous_subtype_val).subtype_mk _).prodMk ?_
        exact continuous_snd.comp (χ.toHomeomorph.symm.continuous.comp
          (((continuous_fibreCoord i).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)) }
  proj_apply p := by
    change mapSpace q hq (BorelConstruction.mk _ _) = _
    rw [mapSpace_mk, χ.proj_apply, mk_normalRep_fibreCoord ⟨p.1.1, p.1.2.1⟩]
  mem_iff p := (mk_mem_subset_iff hD).trans (χ.mem_iff _)

end Checks.ThomClass
