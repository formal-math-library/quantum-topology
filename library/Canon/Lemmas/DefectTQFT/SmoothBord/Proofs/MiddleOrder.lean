/-
Triangulated bordisms with the vertices of the ends before the others.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Renumber
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.GluedNumbers
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TransportedBordism

/-!
# Triangulated bordisms with the vertices of the ends first

In a triangulated bordism with full ends the vertices of the ends may be moved before all others.
The two triangulations have common numbers of their vertices that increase on each simplex.

## Main result

* `DefectTQFT.SmoothedBordism.exists_areNumbered`
-/

open Set

noncomputable section

namespace DefectTQFT.SmoothedBordism

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {s : SmoothedTriangulation X}
  {t : SmoothedTriangulation Y} {M : BordismB X Y}

/-- Numbers for the vertices of a triangulated bordism with full ends: first the incoming end, then
the outgoing one, then the others. -/
theorem exists_endsFirst (μ : SmoothedBordism M s t) (hμ : μ.toBordismTriangulation.IsFull) {K : ℕ}
    (hK : μ.toTriangulation.numVertices ≤ K) :
    ∃ e : Fin μ.toTriangulation.numVertices →
        Fin (s.toTriangulation.numVertices + t.toTriangulation.numVertices + K),
      Function.Injective e ∧ (∀ a, (e (μ.inVertex a)).val = a) ∧
      (∀ b, (e (μ.outVertex b)).val = s.toTriangulation.numVertices + b) ∧
      ∀ v, v ∉ range μ.inVertex → v ∉ range μ.outVertex →
        (e v).val = s.toTriangulation.numVertices + t.toTriangulation.numVertices + v := by
  classical
  let f : Fin μ.toTriangulation.numVertices → ℕ := fun v =>
    if h : v ∈ range μ.inVertex then h.choose else
      if h : v ∈ range μ.outVertex then s.toTriangulation.numVertices + h.choose else
        s.toTriangulation.numVertices + t.toTriangulation.numVertices + v
  have h1 : ∀ a, f (μ.inVertex a) = a := fun a => by
    have h : μ.inVertex a ∈ range μ.inVertex := ⟨a, rfl⟩
    simp only [f, dif_pos h, μ.strictMono_inVertex.injective h.choose_spec]
  have h2 : ∀ b, f (μ.outVertex b) = s.toTriangulation.numVertices + b := fun b => by
    have h : μ.outVertex b ∈ range μ.outVertex := ⟨b, rfl⟩
    have h' : μ.outVertex b ∉ range μ.inVertex := fun ⟨a, ha⟩ => hμ.ne a b ha
    simp only [f, dif_neg h', dif_pos h, μ.strictMono_outVertex.injective h.choose_spec]
  have h3 : ∀ v, v ∉ range μ.inVertex → v ∉ range μ.outVertex →
      f v = s.toTriangulation.numVertices + t.toTriangulation.numVertices + v := fun v h h' => by
    simp only [f, dif_neg h, dif_neg h']
  have hcases : ∀ v, (∃ a, μ.inVertex a = v) ∨ (∃ b, μ.outVertex b = v) ∨
      (v ∉ range μ.inVertex ∧ v ∉ range μ.outVertex) := fun v => by
    by_cases h : v ∈ range μ.inVertex
    · exact .inl h
    by_cases h' : v ∈ range μ.outVertex
    exacts [.inr (.inl h'), .inr (.inr ⟨h, h'⟩)]
  have hlt : ∀ v, f v < s.toTriangulation.numVertices + t.toTriangulation.numVertices + K :=
    fun v => by
      rcases hcases v with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨h, h'⟩
      · rw [h1]; omega
      · rw [h2]; omega
      · rw [h3 v h h']; omega
  refine ⟨fun v => ⟨f v, hlt v⟩, fun v w hvw => ?_, h1, h2, h3⟩
  have hvw : f v = f w := congrArg Fin.val hvw
  rcases hcases v with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨h, h'⟩ <;>
    rcases hcases w with ⟨a', rfl⟩ | ⟨b', rfl⟩ | ⟨k, k'⟩
  · rw [h1, h1] at hvw; rw [Fin.ext hvw]
  · rw [h1, h2] at hvw; omega
  · rw [h1, h3 w k k'] at hvw; omega
  · rw [h2, h1] at hvw; omega
  · rw [h2, h2] at hvw; rw [Fin.ext (Nat.add_left_cancel hvw)]
  · rw [h2, h3 w k k'] at hvw; omega
  · rw [h3 v h h', h1] at hvw; omega
  · rw [h3 v h h', h2] at hvw; omega
  · rw [h3 v h h', h3 w k k'] at hvw; exact Fin.ext (Nat.add_left_cancel hvw)

/-- The same triangulation with the vertices of the ends before the others: both have common
numbers of the vertices that increase on each simplex. -/
theorem exists_areNumbered (μ : SmoothedBordism M s t) (hμ : μ.toBordismTriangulation.IsFull)
    {K : ℕ} (hK : μ.toTriangulation.numVertices ≤ K) :
    ∃ (μ₁ : SmoothedBordism M s t) (e : Fin μ₁.toTriangulation.numVertices →
        Fin (s.toTriangulation.numVertices + t.toTriangulation.numVertices + K)),
      StrictMono e ∧ (∀ a, (e (μ₁.inVertex a)).val = a) ∧
      (∀ b, (e (μ₁.outVertex b)).val = s.toTriangulation.numVertices + b) ∧
      ∃ (N : ℕ) (f : _ → Fin N) (f₁ : _ → Fin N), μ.AreNumbered μ₁ f f₁ := by
  classical
  obtain ⟨e, he, hin, hout, hinn⟩ := μ.exists_endsFirst hμ hK
  obtain ⟨σ, hσ'⟩ := exists_perm_strictMono e he
  have hσ₁ : StrictMono fun a => σ (μ.inVertex a) := fun a b hab =>
    hσ' _ _ (by rw [Fin.lt_def, hin, hin]; exact hab)
  have hσ₂ : StrictMono fun b => σ (μ.outVertex b) := fun a b hab =>
    hσ' _ _ (by rw [Fin.lt_def, hout, hout]; exact Nat.add_lt_add_left hab _)
  let μ₁ : SmoothedBordism M s t := μ.transport hμ (Diffeomorph.refl _ _ _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ σ hσ₁ hσ₂
  have hσin : ∀ a, μ₁.inVertex a = σ (μ.inVertex a) := fun _ => rfl
  have hσout : ∀ b, μ₁.outVertex b = σ (μ.outVertex b) := fun _ => rfl
  have hσ : StrictMono fun v => e (σ.symm v) := fun v w hvw => by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => hvw.ne (σ.symm.injective (he h))
    have := hσ' _ _ h
    simp only [σ.apply_symm_apply] at this
    exact absurd hvw this.asymm
  let n := μ.toTriangulation.numVertices
  let S := range μ.inVertex ∪ range μ.outVertex
  let f₁ : Fin μ₁.toTriangulation.numVertices → Fin (n + n) := fun x =>
    if σ.symm x ∈ S then Fin.castAdd n (σ.symm x) else Fin.natAdd n (σ.symm x)
  have hf₁ : ∀ {v}, v ∈ S → f₁ (σ v) = Fin.castAdd n v := fun {v} hv => by
    simp only [f₁, σ.symm_apply_apply, if_pos hv]
  have hf₁' : ∀ {v}, v ∉ S → f₁ (σ v) = Fin.natAdd n v := fun {v} hv => by
    simp only [f₁, σ.symm_apply_apply, if_neg hv]
  refine ⟨μ₁, fun v => e (σ.symm v), hσ, fun a => ?_, fun b => ?_, n + n, Fin.castAdd n, f₁,
    Fin.castAdd_injective n n, ?_, fun c _ v _ w _ h => h, ?_, fun a => ?_, fun b => ?_,
    fun a b hab => μ.strictMono_inVertex hab, fun a b hab => μ.strictMono_outVertex hab⟩
  · dsimp only
    rw [hσin, σ.symm_apply_apply, hin]
  · dsimp only
    rw [hσout, σ.symm_apply_apply, hout]
  · intro x y hxy
    obtain ⟨v, rfl⟩ := σ.surjective x
    obtain ⟨w, rfl⟩ := σ.surjective y
    refine congrArg σ ?_
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · rw [hf₁ hv, hf₁ hw] at hxy
      exact Fin.castAdd_injective n n hxy
    · rw [hf₁ hv, hf₁' hw] at hxy
      have := congrArg Fin.val hxy
      simp at this
      omega
    · rw [hf₁' hv, hf₁ hw] at hxy
      have := congrArg Fin.val hxy
      simp at this
      omega
    · rw [hf₁' hv, hf₁' hw] at hxy
      exact Fin.natAdd_injective n n hxy
  · rintro c hc x hx y hy hxy
    obtain ⟨v, rfl⟩ := σ.surjective x
    obtain ⟨w, rfl⟩ := σ.surjective y
    have hvw : e v < e w := by simpa using hσ hxy
    have hmem : {v, w} ∈ μ.toTriangulation.faces := (μ.mem_faces_transport hμ _ _ _ σ hσ₁ hσ₂).1
      (μ₁.toTriangulation.down_closed c hc _ (by
        rw [Finset.image_insert, Finset.image_singleton]
        exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
        ⟨σ v, Finset.mem_image_of_mem σ (Finset.mem_insert_self v {w})⟩)
    rw [Fin.lt_def] at hvw
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · rw [hf₁ hv, hf₁ hw]
      rcases hv with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [hin, hin] at hvw
        exact μ.strictMono_inVertex hvw
      · exact absurd hmem (hμ.notMem a b)
      · rw [hout, hin] at hvw
        omega
      · rw [hout, hout] at hvw
        exact μ.strictMono_outVertex (Nat.lt_of_add_lt_add_left hvw)
    · rw [hf₁ hv, hf₁' hw, Fin.lt_def]
      simp
      omega
    · rw [hinn v (fun h => hv (.inl h)) fun h => hv (.inr h)] at hvw
      rcases hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [hin] at hvw
        omega
      · rw [hout] at hvw
        omega
    · rw [hinn v (fun h => hv (.inl h)) fun h => hv (.inr h), hinn w (fun h => hw (.inl h))
        fun h => hw (.inr h)] at hvw
      rw [hf₁' hv, hf₁' hw, Fin.lt_def]
      simp
      omega
  · rw [hσin, hf₁ (.inl ⟨a, rfl⟩)]
  · rw [hσout, hf₁ (.inr ⟨b, rfl⟩)]

end DefectTQFT.SmoothedBordism

end
