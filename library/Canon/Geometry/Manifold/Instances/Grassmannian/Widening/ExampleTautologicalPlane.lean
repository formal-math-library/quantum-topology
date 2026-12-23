import Canon.Geometry.Manifold.Instances.Grassmannian
import Mathlib.Analysis.InnerProductSpace.PiL2


open Bundle Module Set Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Grassmannian.TautologicalPlaneExample

abbrev e (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

theorem e_ne_zero (i : Fin 2) : e i ≠ 0 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) h
  simp [e] at this

def line (i : Fin 2) : Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1 :=
  StiefelManifold.span ⟨fun _ => e i, linearIndependent_unique_iff.2 (e_ne_zero i)⟩

theorem mem_line_iff (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (line i).1 ↔ ∃ a : ℝ, a • e i = x := by
  show x ∈ Submodule.span ℝ (range fun _ : Fin 1 => e i) ↔ _
  rw [Set.range_const, Submodule.mem_span_singleton]

theorem fibre_line_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (∃ p : TotalSpace ℝ (Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1),
      p.proj = line 0 ∧ (p.snd : EuclideanSpace ℝ (Fin 2)) = x) ↔ x 1 = 0 := by
  constructor
  · rintro ⟨⟨X, y⟩, rfl, rfl⟩
    obtain ⟨a, ha⟩ := (mem_line_iff 0 y.1).1 y.2
    rw [← ha]
    simp [e]
  · intro hx
    refine ⟨⟨line 0, ⟨x, (mem_line_iff 0 x).2 ⟨x 0, ?_⟩⟩⟩, rfl, rfl⟩
    ext j
    fin_cases j <;> simp [e, hx]

theorem e_zero_mem_line_zero_not_mem_line_one :
    e 0 ∈ (line 0).1 ∧ e 0 ∉ (line 1).1 := by
  refine ⟨(mem_line_iff 0 (e 0)).2 ⟨1, one_smul ℝ _⟩, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (mem_line_iff 1 (e 0)).1 h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ha
  simp [e] at this

theorem zero_line_zero_ne_zero_line_one :
    (⟨line 0, 0⟩ : TotalSpace ℝ (Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1)) ≠
      ⟨line 1, 0⟩ := by
  intro h
  have h01 : line 0 = line 1 := congrArg TotalSpace.proj h
  have h2 := e_zero_mem_line_zero_not_mem_line_one.1
  rw [h01] at h2
  exact e_zero_mem_line_zero_not_mem_line_one.2 h2

theorem isEmbedding_totalSpace_prod (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] (n : ℕ) (F : Type*) :
    IsEmbedding (fun p : TotalSpace F (Tautological K V n) => (p.proj, (p.snd : V))) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨X, x⟩ ⟨Y, y⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact congrArg (TotalSpace.mk X) (Subtype.ext h)

theorem isEmbedding_pair :
    IsEmbedding (fun p : TotalSpace ℝ (Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1) =>
      (p.proj, (p.snd : EuclideanSpace ℝ (Fin 2)))) :=
  isEmbedding_totalSpace_prod ℝ (EuclideanSpace ℝ (Fin 2)) 1 ℝ

theorem range_pair :
    range (fun p : TotalSpace ℝ (Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1) =>
      (p.proj, (p.snd : EuclideanSpace ℝ (Fin 2)))) = {q | q.2 ∈ q.1.1} := by
  ext ⟨X, x⟩
  constructor
  · rintro ⟨⟨Y, y⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact y.2
  · intro hx
    exact ⟨⟨X, ⟨x, hx⟩⟩, rfl⟩

theorem continuous_fibre_line_zero :
    Continuous (fun x : (line 0).1 =>
      (⟨line 0, x⟩ : TotalSpace ℝ (Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1))) :=
  continuous_induced_rng.2 (continuous_const.prodMk continuous_subtype_val)

theorem not_inseparable_e_zero_zero :
    ¬ Inseparable
      (⟨line 0, ⟨e 0, e_zero_mem_line_zero_not_mem_line_one.1⟩⟩ :
        TotalSpace ℝ (Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1))
      ⟨line 0, 0⟩ := fun h =>
  e_ne_zero 0 (h.map (continuous_snd.comp isEmbedding_pair.continuous)).eq

theorem exists_homeomorph_projectivization_line (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] : ∃ h : Grassmannian ℝ V 1 ≃ₜ ℙ ℝ V, ∀ X, (h X).submodule = X.1 := by
  have hq : IsQuotientMap (Projectivization.mk' ℝ : {v : V // v ≠ 0} → ℙ ℝ V) :=
    isQuotientMap_quotient_mk'
  have hr : ∀ v : StiefelManifold ℝ V 1, range v.1 = {v.1 0} := fun v => by
    ext x; simp only [mem_range, eq_comm, Fin.exists_fin_one, Fin.isValue, mem_singleton_iff]
  refine ⟨{ toFun := fun X => Projectivization.mk'' X.1 (Module.finrank_eq_of_rank_eq X.2)
            invFun := fun p => StiefelManifold.span
              ⟨fun _ => p.rep, linearIndependent_unique_iff.2 p.rep_nonzero⟩
            left_inv := fun X => Subtype.ext ?_
            right_inv := fun p => Projectivization.submodule_injective ?_
            continuous_toFun := continuous_coinduced_dom.2 ?_
            continuous_invFun := hq.continuous_iff.2 ?_ }, fun X => ?_⟩
  · beta_reduce
    show Submodule.span ℝ (range fun _ : Fin 1 => _) = _
    rw [Set.range_const, ← Projectivization.submodule_eq, Projectivization.submodule_mk'']
  · beta_reduce
    rw [Projectivization.submodule_mk'']
    show Submodule.span ℝ (range fun _ : Fin 1 => p.rep) = _
    rw [Set.range_const, ← Projectivization.submodule_eq]
  · have hc : Continuous fun v : StiefelManifold ℝ V 1 =>
        Projectivization.mk' ℝ ⟨v.1 0, v.2.ne_zero 0⟩ :=
      hq.continuous.comp (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _)
    refine hc.congr fun v => Projectivization.submodule_injective ?_
    show (Projectivization.mk ℝ (v.1 0) (v.2.ne_zero 0)).submodule =
      (Projectivization.mk'' _ _).submodule
    rw [Projectivization.submodule_mk'', Projectivization.submodule_mk]
    show _ = Submodule.span ℝ (range v.1)
    rw [hr v]
  · have hc : Continuous fun v : {v : V // v ≠ 0} =>
        StiefelManifold.span (⟨fun _ => v.1, linearIndependent_unique_iff.2 v.2⟩ :
          StiefelManifold ℝ V 1) :=
      (continuous_coinduced_rng : Continuous (StiefelManifold.span :
        StiefelManifold ℝ V 1 → Grassmannian ℝ V 1)).comp
        ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _)
    refine hc.congr fun v => Subtype.ext ?_
    show Submodule.span ℝ (range fun _ : Fin 1 => v.1) =
      Submodule.span ℝ (range fun _ : Fin 1 => (Projectivization.mk ℝ v.1 v.2).rep)
    rw [Set.range_const, Set.range_const, ← Projectivization.submodule_eq,
      Projectivization.submodule_mk]
  · exact Projectivization.submodule_mk'' _ _

theorem exists_homeomorph_totalSpace_projectivization (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] :
    ∃ h : TotalSpace ℝ (Tautological ℝ V 1) ≃ₜ TotalSpace ℝ (Projectivization.Tautological ℝ V),
      ∀ p, (h p).proj.submodule = p.proj.1 ∧ ((h p).snd : V) = p.snd := by
  obtain ⟨g, hg⟩ := exists_homeomorph_projectivization_line V
  have hg' : ∀ q : ℙ ℝ V, (g.symm q).1 = q.submodule := fun q => by
    rw [← hg, Homeomorph.apply_symm_apply]
  have hG : Continuous fun p : TotalSpace ℝ (Tautological ℝ V 1) => (p.proj, (p.snd : V)) :=
    continuous_induced_dom
  have hP : Continuous (Projectivization.Tautological.inclusion ℝ V) := continuous_induced_dom
  refine ⟨{
      toFun := fun p => ⟨g p.proj, ⟨p.snd, (hg p.proj).symm ▸ p.snd.2⟩⟩
      invFun := fun q => ⟨g.symm q.proj, ⟨q.snd, (hg' q.proj).symm ▸ q.snd.2⟩⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_induced_rng.2
        ((g.continuous.comp (continuous_fst.comp hG)).prodMk (continuous_snd.comp hG))
      continuous_invFun := continuous_induced_rng.2
        ((g.symm.continuous.comp (continuous_fst.comp hP)).prodMk (continuous_snd.comp hP)) },
    fun p => ⟨hg p.proj, rfl⟩⟩
  · rintro ⟨X, x⟩
    have key : ∀ Y Z : Grassmannian ℝ V 1, Y = Z → ∀ (v : V) (hY : v ∈ Y.1) (hZ : v ∈ Z.1),
        (⟨Y, ⟨v, hY⟩⟩ : TotalSpace ℝ (Tautological ℝ V 1)) = ⟨Z, ⟨v, hZ⟩⟩ := by
      rintro Y Z rfl v hY hZ
      rfl
    exact key _ _ (g.symm_apply_apply X) x.1 _ x.2
  · rintro ⟨q, x⟩
    have key : ∀ r s : ℙ ℝ V, r = s → ∀ (v : V) (hr : v ∈ r.submodule) (hs : v ∈ s.submodule),
        (⟨r, ⟨v, hr⟩⟩ : TotalSpace ℝ (Projectivization.Tautological ℝ V)) = ⟨s, ⟨v, hs⟩⟩ := by
      rintro r s rfl v hr hs
      rfl
    exact key _ _ (g.apply_symm_apply q) x.1 _ x.2

end Grassmannian.TautologicalPlaneExample
