/-
The common numbering of the ends of triangulated bordisms.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness
import Canon.DefectTQFT.Proofs.PL.FullBordism

/-!
# Normal numberings of triangulated bordisms

After the simplices that spoil fullness are starred, the vertices off the ends can be moved above
those of the ends, and then the vertices of the incoming end go to even and those of the outgoing
end to odd numbers by a renaming that increases on each face. So every triangulated bordism is
joined by oriented moves, and one such renaming, to a triangulation with full ends whose numbering
on the ends depends only on the triangulations of the ends.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

* `DefectTQFT.BordismTriangulation.rename_endFaces`: the renamed faces of the ends.
* `DefectTQFT.BordismTriangulation.IsFull.boundaryPart_eq`: full ends.
* `DefectTQFT.BordismTriangulation.exists_normalNumbering`: the numbering.
-/

open Finset Function Pachner
open Canon.Stellar (baseFaces push)
open DefectTQFT.Away (pushCycle)

noncomputable section

namespace DefectTQFT

/-- Renaming a chain as a function is pushing it forward. -/
theorem pushCycle_push {U V : Type*} {d : ℕ} (π : Equiv.Perm V) (φ : U → V)
    (c : (Fin (d + 1) → U) →₀ ℤ) : pushCycle π ⇑(push φ c) = ⇑(push (π ∘ φ) c) := by
  funext g
  rw [← Canon.Stellar.push_push]
  show push φ c (π.symm ∘ g) = push π (push φ c) g
  rw [show push π (push φ c) g = push π (push φ c) (π ∘ (π.symm ∘ g)) by
    rw [← comp_assoc, π.self_comp_symm, id_comp]]
  exact (Finsupp.mapDomain_apply π.injective.comp_left _ _).symm

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

namespace BordismTriangulation

/-- The renamed faces of the ends depend only on the numbers of the vertices of the ends. -/
theorem rename_endFaces {V : Type*} [DecidableEq V] (τ : BordismTriangulation W τ₁ τ₂)
    (φ : Fin τ.toTriangulation.numVertices → V) :
    rename φ (insert ∅ τ.endFaces) =
      insert ∅ ((fun r => r.image (φ ∘ τ.inVertex)) '' τ₁.toTriangulation.faces ∪
        (fun r => r.image (φ ∘ τ.outVertex)) '' τ₂.toTriangulation.faces) := by
  simp only [rename, endFaces, Set.image_insert_eq, image_empty, Set.image_union, Set.image_image,
    image_image]

/-- With full ends the faces inside the vertices of the ends are the faces of the ends. -/
theorem IsFull.boundaryPart_eq {V : Type*} [DecidableEq V] {t : BordismTriangulation W τ₁ τ₂}
    (ht : t.IsFull) (φ : Fin t.toTriangulation.numVertices ↪ V) :
    boundaryPart (univ.image (φ ∘ ht.toFullEnds.endsVertex))
        (rename φ (baseFaces t.toTriangulation.complex)) =
      rename φ (insert ∅ t.endFaces) := by
  classical
  have hend : ∀ v, (∃ u, ht.toFullEnds.endsVertex u = v) →
      (∃ a, t.inVertex a = v) ∨ ∃ b, t.outVertex b = v := by
    rintro v ⟨u, rfl⟩
    induction u using Fin.addCases with
    | left a => exact Or.inl ⟨a, (ht.toFullEnds.endsVertex_castAdd a).symm⟩
    | right b => exact Or.inr ⟨b, (ht.toFullEnds.endsVertex_natAdd b).symm⟩
  ext s
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hP⟩
    rcases hu with rfl | hu
    · exact ⟨∅, Or.inl rfl, rfl⟩
    refine ⟨u, Or.inr ?_, rfl⟩
    have hv : ∀ v ∈ u, (∃ a, t.inVertex a = v) ∨ ∃ b, t.outVertex b = v := fun v hv => by
      obtain ⟨x, -, hx⟩ := mem_image.1 (hP (mem_image_of_mem φ hv))
      exact hend v ⟨x, φ.injective hx⟩
    obtain ⟨w, hw⟩ := t.toTriangulation.nonempty_of_mem u hu
    rcases hv w hw with ⟨a, ha⟩ | ⟨b, hb⟩
    · let r := univ.filter fun a => t.inVertex a ∈ u
      have hr : r.image t.inVertex = u := by
        refine subset_antisymm (image_subset_iff.2 fun a ha => (mem_filter.1 ha).2) fun v hv' => ?_
        rcases hv v hv' with ⟨a', rfl⟩ | ⟨b', rfl⟩
        · exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hv'⟩)
        · exact absurd (t.toTriangulation.down_closed u hu _
            (insert_subset (ha ▸ hw) (singleton_subset_iff.2 hv')) (insert_nonempty _ _))
            (ht.notMem a b')
      exact Or.inl ⟨r, ht.inVertex_reflect r (hr.symm ▸ hu), hr⟩
    · let r := univ.filter fun b => t.outVertex b ∈ u
      have hr : r.image t.outVertex = u := by
        refine subset_antisymm (image_subset_iff.2 fun b hb => (mem_filter.1 hb).2) fun v hv' => ?_
        rcases hv v hv' with ⟨a', rfl⟩ | ⟨b', rfl⟩
        · exact absurd (t.toTriangulation.down_closed u hu _
            (insert_subset hv' (singleton_subset_iff.2 (hb ▸ hw))) (insert_nonempty _ _))
            (ht.notMem a' b)
        · exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hv'⟩)
      exact Or.inr ⟨r, ht.outVertex_reflect r (hr.symm ▸ hu), hr⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, hu.imp id fun h => t.endFaces_subset h, rfl⟩, image_subset_iff.2 fun v hv => ?_⟩
    rcases hu with rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · simp at hv
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hv
      exact mem_image.2 ⟨Fin.castAdd _ a, mem_univ _,
        congrArg φ (ht.toFullEnds.endsVertex_castAdd a)⟩
    · obtain ⟨b, -, rfl⟩ := mem_image.1 hv
      exact mem_image.2 ⟨Fin.natAdd _ b, mem_univ _,
        congrArg φ (ht.toFullEnds.endsVertex_natAdd b)⟩

/-- **Normal numbering.** A triangulated bordism reaches by oriented moves a filling that a
renaming, increasing on each face, carries to one with full ends numbered `2 a` and `2 b + 1`. -/
theorem exists_normalNumbering (τ : BordismTriangulation W τ₁ τ₂) :
    ∃ (t : BordismTriangulation W τ₁ τ₂) (ψ φ : Fin t.toTriangulation.numVertices ↪ ℕ) (f : ℕ → ℕ),
      t.IsFull ∧ (∀ a, φ (t.inVertex a) = 2 * a) ∧ (∀ b, φ (t.outVertex b) = 2 * b + 1) ∧
      (∀ a, ψ (t.inVertex a) = τ.inVertex a) ∧ (∀ b, ψ (t.outVertex b) = τ.outVertex b) ∧
      Relation.ReflTransGen (OrientedMove (rename Fin.valEmbedding (insert ∅ τ.endFaces)) (m + 1))
        (rename Fin.valEmbedding (baseFaces τ.toTriangulation.complex),
          ⇑(push Fin.valEmbedding (signedTuples τ.toTriangulation τ.sign)))
        (rename ψ (baseFaces t.toTriangulation.complex),
          ⇑(push ψ (signedTuples t.toTriangulation t.sign))) ∧
      f ∘ ψ = φ ∧ Set.InjOn f (vertexSet (rename ψ (baseFaces t.toTriangulation.complex))) ∧
      ∀ s ∈ rename ψ (baseFaces t.toTriangulation.complex), StrictMonoOn f (s : Set ℕ) := by
  classical
  obtain ⟨t, ht, hin, hout, hB, hch⟩ := τ.exists_full
  set N := t.toTriangulation.numVertices
  set M := 2 * (τ₁.toTriangulation.numVertices + τ₂.toTriangulation.numVertices)
  let IsIn : Fin N → Prop := fun v => ∃ a, t.inVertex a = v
  let IsOut : Fin N → Prop := fun v => ∃ b, t.outVertex b = v
  let ψ₀ : Fin N → ℕ := fun v => if IsIn v ∨ IsOut v then v else N + v
  let φ₀ : Fin N → ℕ := fun v =>
    if h : IsIn v then 2 * h.choose else if h' : IsOut v then 2 * h'.choose + 1 else M + v
  have hin_ne : ∀ {v}, IsIn v → ¬IsOut v := fun ⟨a, ha⟩ ⟨b, hb⟩ => ht.ne a b (ha.trans hb.symm)
  have ψin : ∀ a, ψ₀ (t.inVertex a) = t.inVertex a := fun a => if_pos (Or.inl ⟨a, rfl⟩)
  have ψout : ∀ b, ψ₀ (t.outVertex b) = t.outVertex b := fun b => if_pos (Or.inr ⟨b, rfl⟩)
  have φin : ∀ a, φ₀ (t.inVertex a) = 2 * a := fun a => by
    have h : IsIn (t.inVertex a) := ⟨a, rfl⟩
    simp only [φ₀, dif_pos h, t.strictMono_inVertex.injective h.choose_spec]
  have φout : ∀ b, φ₀ (t.outVertex b) = 2 * b + 1 := fun b => by
    have h : IsOut (t.outVertex b) := ⟨b, rfl⟩
    simp only [φ₀, dif_neg fun h' => hin_ne h' h, dif_pos h,
      t.strictMono_outVertex.injective h.choose_spec]
  -- the three kinds of vertices
  have hcases : ∀ v, (∃ a, t.inVertex a = v) ∨ (∃ b, t.outVertex b = v) ∨
      (ψ₀ v = N + v ∧ φ₀ v = M + v) := fun v => by
    by_cases h : IsIn v
    · exact Or.inl h
    by_cases h' : IsOut v
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr ⟨by simp [ψ₀, h, h'], by simp [φ₀, h, h']⟩)
  have hψi : Injective ψ₀ := fun v w e => by
    simp only [ψ₀] at e
    have := v.isLt
    have := w.isLt
    split_ifs at e <;> exact Fin.ext (by omega)
  have hφi : Injective φ₀ := fun v w e => by
    rcases hcases v with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨-, hv⟩ <;>
      rcases hcases w with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨-, hw⟩
    all_goals
      first
        | rw [φin, φin] at e; rw [Fin.ext (show (a : ℕ) = b by omega)]
        | rw [φout, φout] at e; rw [Fin.ext (show (a : ℕ) = b by omega)]
        | rw [φin, φout] at e; omega
        | rw [φin, hw] at e; have := a.isLt; omega
        | rw [φout, hw] at e; have := a.isLt; omega
        | rw [hv, φin] at e; have := b.isLt; omega
        | rw [hv, φout] at e; have := b.isLt; omega
        | rw [hv, hw] at e; exact Fin.ext (by omega)
  let ψ : Fin N ↪ ℕ := ⟨ψ₀, hψi⟩
  let φ : Fin N ↪ ℕ := ⟨φ₀, hφi⟩
  let f : ℕ → ℕ := Function.extend ψ φ id
  have hfψ : ∀ v, f (ψ v) = φ v := fun v => ψ.injective.extend_apply _ _ v
  refine ⟨t, ψ, φ, f, ht, φin, φout, fun a => (ψin a).trans (hin a),
    fun b => (ψout b).trans (hout b), hch.trans ?_, funext hfψ, ?_, ?_⟩
  · -- the vertices off the ends are moved up by a permutation fixing the ends
    obtain ⟨π, hπ⟩ := exists_perm_eqOn (S := univ.image (Fin.valEmbedding : Fin N ↪ ℕ))
      (f := Function.extend (Fin.val : Fin N → ℕ) ψ id) fun x hx y hy e => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hx
        obtain ⟨w, -, rfl⟩ := mem_image.1 hy
        replace e : extend Fin.val ψ id (v : ℕ) = extend Fin.val ψ id (w : ℕ) := e
        rw [Fin.val_injective.extend_apply, Fin.val_injective.extend_apply] at e
        rw [ψ.injective e]
    have hπψ : π ∘ (Fin.valEmbedding : Fin N ↪ ℕ) = ψ := funext fun v =>
      (hπ _ (mem_image_of_mem _ (mem_univ v))).trans (Fin.val_injective.extend_apply _ _ v)
    have hfix : ∀ s ∈ rename Fin.valEmbedding (insert ∅ t.endFaces), ∀ x ∈ s, π x = x := by
      rintro _ ⟨s, hs, rfl⟩ x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      refine (congrFun hπψ v).trans ?_
      rcases hs with rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
      · simp at hv
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hv
        exact ψin a
      · obtain ⟨b, -, rfl⟩ := mem_image.1 hv
        exact ψout b
    have h := ((t.isFilling Fin.valEmbedding).orientedMoves_rename (by omega) (t.isOrientation _)
      π hfix).2
    rwa [pushCycle_push, rename_rename, hπψ, hB] at h
  · intro x hx y hy e
    obtain ⟨s, -, hs⟩ := hx
    obtain ⟨v, -, rfl⟩ := mem_image.1 ((show s.image ψ = {x} from hs).symm ▸ mem_singleton_self x)
    obtain ⟨s', -, hs'⟩ := hy
    obtain ⟨w, -, rfl⟩ := mem_image.1 ((show s'.image ψ = {y} from hs').symm ▸ mem_singleton_self y)
    rw [hfψ, hfψ] at e
    rw [φ.injective e]
  · rintro _ ⟨u, hu, rfl⟩ x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [hfψ, hfψ]
    change ψ₀ v < ψ₀ w at hxy
    show φ₀ v < φ₀ w
    have hvw : {v, w} ∈ t.toTriangulation.faces :=
      t.toTriangulation.down_closed u (hu.resolve_left (ne_empty_of_mem hv)) _
        (insert_subset hv (singleton_subset_iff.2 hw)) (insert_nonempty _ _)
    have := v.isLt
    have := w.isLt
    rcases hcases v with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨hv', hv''⟩ <;>
      rcases hcases w with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨hw', hw''⟩
    · rw [ψin, ψin] at hxy
      have hab : a < b := t.strictMono_inVertex.lt_iff_lt.1 (Fin.lt_def.2 hxy)
      rw [φin, φin]
      omega
    · exact absurd hvw (ht.notMem a b)
    · rw [φin, hw'']
      have := a.isLt
      omega
    · exact absurd (pair_comm (t.outVertex a) (t.inVertex b) ▸ hvw) (ht.notMem b a)
    · rw [ψout, ψout] at hxy
      have hab : a < b := t.strictMono_outVertex.lt_iff_lt.1 (Fin.lt_def.2 hxy)
      rw [φout, φout]
      omega
    · rw [φout, hw'']
      have := a.isLt
      omega
    · rw [hv', ψin] at hxy
      omega
    · rw [hv', ψout] at hxy
      omega
    · rw [hv'', hw'']
      omega

end BordismTriangulation

end DefectTQFT

end
