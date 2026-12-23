/-
Interior points of manifolds under gluing.
-/
import Canon.BlobComplex.Manifold

/-!
# Interior points under gluing

Gluing decompositions identify only boundary points and keep interior points interior.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- An interior point stays interior after gluing. -/
theorem Gluing.proj_notMem_boundary {X W : Manifold (k + 1)} (g : Gluing X W) {x : X}
    (hx : x ∉ TopManifold.boundary (k + 1) X) :
    g.proj x ∉ TopManifold.boundary (k + 1) W := by
  have hopen : IsOpen (TopManifold.boundary (k + 1) X)ᶜ :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      X.isTopologicalManifold.exists_halfSpace_chart).isOpen_compl
  have hsingle : ∀ a : X, a ∉ TopManifold.boundary (k + 1) X → ∀ b, g.proj a = g.proj b → a = b :=
    fun a ha b h => by
      rcases (g.proj_eq_iff a b).1 h with h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd (h ▸ (g.fst p).2) ha
      · exact absurd (h ▸ (g.snd p).2) ha
  have hq : IsQuotientMap g.proj :=
    g.proj.continuous.isClosedMap.isQuotientMap g.proj.continuous g.proj_surjective
  have hf : IsOpenEmbedding (fun a : ((TopManifold.boundary (k + 1) X)ᶜ : Set X) => g.proj a) := by
    refine .of_continuous_injective_isOpenMap (g.proj.continuous.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (hsingle a.1 a.2 b.1 h)) fun V hV => ?_
    obtain ⟨V', hV', rfl⟩ := hV
    rw [← hq.isOpen_preimage]
    convert hopen.inter hV' using 1
    ext b
    constructor
    · rintro ⟨a, ha, h⟩
      obtain rfl := hsingle a.1 a.2 b h
      exact ⟨a.2, ha⟩
    · rintro ⟨hb, hb'⟩
      exact ⟨⟨b, hb⟩, hb', rfl⟩
  exact fun h => hx ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
    hopen.isOpenEmbedding_subtypeVal ⟨x, hx⟩).2
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hf ⟨x, hx⟩).1 h))

/-- Gluing decompositions identify only boundary points. -/
theorem GluingSequence.eq_of_proj_eq : ∀ {k : ℕ} {X W : Manifold (k + 1)}
    (h : GluingSequence X W) {x y : X}, x ∉ TopManifold.boundary (k + 1) X →
      h.proj x = h.proj y → x = y
  | _, _, _, .homeo e, _, _, _, hxy => e.injective hxy
  | _, _, _, .glue g h, x, y, hx, hxy => by
    rcases (g.proj_eq_iff x y).1 (h.eq_of_proj_eq (g.proj_notMem_boundary hx) hxy) with
      e | ⟨p, ⟨e, -⟩ | ⟨e, -⟩⟩
    · exact e
    · exact absurd (e ▸ (g.fst p).2) hx
    · exact absurd (e ▸ (g.snd p).2) hx

/-- Gluing decompositions map interior points to interior points. -/
theorem GluingSequence.proj_notMem_boundary : ∀ {k : ℕ} {X W : Manifold (k + 1)}
    (h : GluingSequence X W) {x : X}, x ∉ TopManifold.boundary (k + 1) X →
      h.proj x ∉ TopManifold.boundary (k + 1) W
  | _, _, _, .homeo e, x, hx => fun h => hx
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).1 h)
  | _, _, _, .glue g h, _, hx => h.proj_notMem_boundary (g.proj_notMem_boundary hx)

end BlobComplex

end
