import Canon.CobordismLurie.FibrewiseSimplex
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# The members of a fibrewise bounded family are bordisms

Member-by-member boundedness is exactly what makes the member over each point of the extended
simplex, and not only over its vertices, a bordism bounded in the auxiliary vector space.

## Main results

* `CobordismLurie.FibPBordSimplex.exists_member_at`: the member over a point is a `0`-simplex of
  the uniformly bounded bordisms.
-/

open HigherBord

namespace CobordismLurie

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The member of a fibrewise bounded family over any point `s` of the extended simplex is a
bordism of the library, a `0`-simplex with the intervals at `s`. -/
theorem FibPBordSimplex.exists_member_at (σ : FibPBordSimplex r n d k l) (s : ExtSimplex l) :
    ∃ τ : PBordSimplex r n d k 0,
      (∀ i j t, (τ.I i).a j t = (σ.I i).a j s ∧ (τ.I i).b j t = (σ.I i).b j s) ∧
        τ.M = {y | (y.1, y.2.1, s) ∈ σ.M} := by
  let I : ∀ i : Fin d, IntSimplex (k i) 0 := fun i =>
    { a := fun j _ => (σ.I i).a j s
      b := fun j _ => (σ.I i).b j s
      smooth_a := fun j => ExtSimplex.isSmooth_const _
      smooth_b := fun j => ExtSimplex.isSmooth_const _
      lt := fun j _ => (σ.I i).lt j s
      a_mono := fun i' j h _ => (σ.I i).a_mono i' j h s
      b_mono := fun i' j h _ => (σ.I i).b_mono i' j h s }
  have hcont : Continuous (Total.atPoint (r := r) (d := d) s) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have hbdd : Bornology.IsBounded (Prod.fst '' (Total.atPoint s ⁻¹' σ.M)) := by
    refine (σ.isBounded_fibre s).subset ?_
    rintro v ⟨x, hx, rfl⟩
    exact ⟨Total.atPoint s x, ⟨hx, rfl⟩, rfl⟩
  have hclosed : ∀ x ∈ closure (Total.atPoint s ⁻¹' σ.M), x.2 ∈ boxFamily I →
      x ∈ Total.atPoint s ⁻¹' σ.M :=
    fun x hx hbox => σ.isClosed _ (hcont.closure_preimage_subset _ hx) hbox
  refine ⟨{ I := I
            M := Total.atPoint s ⁻¹' σ.M
            subset_box := fun x hx => σ.subset_box _ hx
            isBounded := hbdd
            isClosed := hclosed
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
            submersion := ?_
            cut_submersive := ?_ }, fun i j t => ⟨rfl, rfl⟩, rfl⟩
  · intro x hx
    rw [← Ambient.atPoint_preimage_image]
    have h := σ.submersion _ hx
    rw [Total.toAmbient_atPoint] at h
    refine h.preimage_linear (Ambient.atPoint r d s) ?_ ?_ ?_ fun e he =>
      mem_simplexDirection_of_atPoint he
    · rw [finrank_ambient, finrank_ambient]; omega
    · intro K hK y
      exact Ambient.exists_atPoint_add s K (fun h hh => hK h hh) y
    · intro K hK w' hw'
      refine ⟨0, ?_, ?_⟩
      · rw [map_zero]
        exact K.zero_mem
      · rw [map_zero, eq_zero_of_mem_simplexDirection_zero hw']
  · intro i j x hx h1 h2
    rw [← Ambient.atPoint_preimage_image]
    have h := σ.cut_submersive i j _ hx h1 h2
    rw [Total.toAmbient_atPoint] at h
    refine h.preimage_linear (Ambient.atPoint r d s) ?_ ?_ ?_ fun e he =>
      ⟨trivial, mem_simplexDirection_of_atPoint he.2⟩
    · rw [finrank_ambient, finrank_ambient]; omega
    · intro K hK y
      refine Ambient.exists_atPoint_add s K (fun h hh => ?_) y
      obtain ⟨e, heK, he⟩ := hK (0, h) ⟨Submodule.mem_top, hh⟩
      exact ⟨e, heK, congrArg Prod.snd he⟩
    · rintro K hK ⟨u, h'⟩ ⟨-, hh'⟩
      obtain ⟨e, heK, he⟩ := hK (u, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
      have he1 : (fun j : {j : Fin d // i ≤ j} => e.2.1 j.1) = u := congrArg Prod.fst he
      have he2 : e.2.2 = 0 := congrArg Prod.snd he
      refine ⟨(e.1, e.2.1, 0), ?_, ?_⟩
      · have : Ambient.atPoint r d s (e.1, e.2.1, 0) = e := by
          rw [Ambient.atPoint_apply]
          simp [← he2]
        rw [this]
        exact heK
      · change ((fun j : {j : Fin d // i ≤ j} => e.2.1 j.1), (0 : Fin (0 + 1) → ℝ)) = (u, h')
        have hh0 : h' = 0 := eq_zero_of_mem_simplexDirection_zero hh'
        rw [he1, hh0]

end CobordismLurie
