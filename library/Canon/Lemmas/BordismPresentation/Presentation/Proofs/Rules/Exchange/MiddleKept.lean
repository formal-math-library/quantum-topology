/-
Diffeomorphisms between a split and a join which keep the composite keep the value.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Colours
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Invariance
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Opposite

/-!
# Kept middles

A diffeomorphism inserted between a handle of index two and one of index one without changing the
composite moves only spheres.  Some sphere which it moves has with its image a common image under
one of the handles, so an exchange of the two moves fewer and keeps that handle.  If no such sphere
existed, a colouring of the components of the two ends would separate linked points.

## Main results

* `BordismPresentation.Surgery.StandardPieces.el_comp_mapOf_comp_el`: the value is kept.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {K L M : ClosedOrientedManifold 2} {A : L ⟶ K} {B : L ⟶ M} {c : C(Circle, K.carrier)}
  {γ : C(Circle, M.carrier)}

/-- **A moved component has a common image with the next one.** -/
theorem exists_shared (hA : IsBelt A c) (hB : IsBelt B γ)
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hf : L.orientation.Preserves L.orientation f}
    (h : (Hom.reverse A : K ⟶ L) ≫ (Hom.ofDiffeo f hf : L ⟶ L) ≫ B =
      (Hom.reverse A : K ⟶ L) ≫ B) {z₀ : L.carrier} (hz₀ : f z₀ ∉ connectedComponent z₀) :
    ∃ z, f z ∉ connectedComponent z ∧
      ((∃ k, Linked A z k ∧ Linked A (f z) k) ∨ ∃ m, Linked B z m ∧ Linked B (f z) m) := by
  by_contra hno
  push Not at hno
  have hB' : IsBelt ((Hom.ofDiffeo f hf : L ⟶ L) ≫ B) γ := hB.of_comm (Side.comm_moveBottom f hf B)
  have hlink : ∀ {w m}, Linked ((Hom.ofDiffeo f hf : L ⟶ L) ≫ B) w m ↔ Linked B (f w) m :=
    fun {w m} => (linked_iff_of_comm (Side.comm_moveBottom f hf B) w m).symm
  have key : ∀ z, f z ∉ connectedComponent z →
      Linked A z (c 1) ∧ ¬Linked A (f z) (c 1) := fun z hz => by
    obtain ⟨hnA, hnB⟩ := hno z hz
    obtain ⟨a, ha⟩ := hA.exists_linked z
    obtain ⟨a', ha'⟩ := hA.exists_linked (f z)
    obtain ⟨b, hb⟩ := hB.exists_linked z
    obtain ⟨d, hd⟩ := hB.exists_linked (f z)
    have hac : a ∉ connectedComponent a' := fun hm =>
      hnA a ha (ha'.congr mem_connectedComponent hm)
    have hbd : b ∉ connectedComponent d := fun hm =>
      hnB b hb (hd.congr mem_connectedComponent hm)
    have hA2 : Linked A z (c 1) → ¬Linked A (f z) (c 1) := fun h₁ h₂ => hnA (c 1) h₁ h₂
    have hB2 : Linked B z (γ 1) → ¬Linked B (f z) (γ 1) := fun h₁ h₂ => hnB (γ 1) h₁ h₂
    have hold : Linked ((Hom.reverse A : K ⟶ L) ≫ B) a b := ha.reverse.comp hb
    have hnew : Linked ((Hom.reverse A : K ⟶ L) ≫ (Hom.ofDiffeo f hf : L ⟶ L) ≫ B) a d :=
      ha.reverse.comp (hlink.2 hd)
    by_cases hz' : Linked A z (c 1)
    · exact ⟨hz', hA2 hz'⟩
    exfalso
    by_cases hd' : Linked B (f z) (γ 1)
    · -- the component is alone at both ends
      have hz'' : ¬Linked B z (γ 1) := fun h' => hB2 h' hd'
      exact hbd <| mem_connectedComponent_symm <| (hA.iff_of_linked_reverse_comp hB
        (U := (· ∈ connectedComponent a)) (V := (· ∈ connectedComponent b))
        (mem_connectedComponent_congr a) (mem_connectedComponent_congr b)
        (fun w k m hk hm => (hA.mem_iff_of_linked hz' ha hk).trans
          (hB.mem_iff_of_linked hz'' hb hm).symm) (h ▸ hnew)).1 mem_connectedComponent
    · -- the new edge is alone at both ends
      exact hbd <| (hA.iff_of_linked_reverse_comp hB'
        (U := (· ∈ connectedComponent a)) (V := (· ∈ connectedComponent d))
        (mem_connectedComponent_congr a) (mem_connectedComponent_congr d)
        (fun w k m hk hm => ((hA.mem_iff_of_linked hz' ha hk).trans
          (apply_mem_connectedComponent f.toHomeomorph).symm).trans
            (hB.mem_iff_of_linked hd' hd (hlink.1 hm)).symm) (h.symm ▸ hold)).1
        mem_connectedComponent
  have hz₁ : f (f z₀) ∉ connectedComponent (f z₀) := fun hm =>
    hz₀ ((apply_mem_connectedComponent f.toHomeomorph).1 hm)
  exact (key z₀ hz₀).2 (key _ hz₁).1

namespace StandardPieces

variable {S : StandardPieces D Z}

/-- A diffeomorphism of the incoming surface which keeps a handle keeps its values. -/
theorem el_comp_mapOf_of_comp (hA : IsBelt A c) {τ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}
    {hτ : L.orientation.Preserves L.orientation τ}
    (h : (Hom.ofDiffeo τ hτ : L ⟶ L) ≫ A = A) :
    CategoryStruct.comp (X := K) (Y := L) (Z := L) (Hom.reverse A) (Hom.ofDiffeo τ hτ) =
        Hom.reverse A ∧
      S.mapOf _ (diffeoClasses.ofDiffeo τ hτ) ≫ S.el (.one c hA) = S.el (.one c hA) ∧
      S.el (Piece.one c hA).reverse ≫ S.mapOf _ (diffeoClasses.ofDiffeo τ hτ) =
        S.el (Piece.one c hA).reverse := by
  have t : (Piece.one c hA).IsTranslate τ hτ (Diffeomorph.refl (𝓡 2) K.carrier ∞)
      (preserves_refl K) (.one c hA) :=
    ⟨((congrArg (A ≫ ·) (Hom.ofDiffeo_refl _)).trans (Category.comp_id A)).trans h.symm,
      rfl, .none, .some (SameCircle.refl _)⟩
  refine ⟨(comm_reverse t.comm).trans (by rw [Hom.ofDiffeo_refl]; exact Category.id_comp _),
    ?_, ?_⟩
  · have e := S.natural_el _ _ _ _ t
    rw [S.mapOf_ofDiffeo_eq_id (Hom.ofDiffeo_refl _), Category.comp_id] at e
    exact e.symm
  · have e := S.natural_el _ _ _ _ t.reverse
    rwa [S.mapOf_ofDiffeo_eq_id (Hom.ofDiffeo_refl _), Category.id_comp] at e

/-- **The middle does not matter.**  A diffeomorphism inserted between a handle of index two and
one of index one which keeps the composite keeps the value. -/
theorem el_comp_mapOf_comp_el (S : StandardPieces D Z) (hA : IsBelt A c) (hB : IsBelt B γ)
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hf : L.orientation.Preserves L.orientation f}
    (h : (Hom.reverse A : K ⟶ L) ≫ (Hom.ofDiffeo f hf : L ⟶ L) ≫ B =
      (Hom.reverse A : K ⟶ L) ≫ B) :
    S.el (Piece.one c hA).reverse ≫ S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫
        S.el (.one γ hB) =
      S.el (Piece.one c hA).reverse ≫ S.el (.one γ hB) := by
  generalize hn : Nat.card {x : ConnectedComponents L.carrier //
    ConnectedComponents.mk (f x.out) ≠ x} = n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    have hact : ActsThroughTracks (f.toHomeomorph : C(L.carrier, L.carrier)) := by
      obtain ⟨W₁, e₁⟩ := Hom.exists_rep A
      obtain ⟨W₂, e₂⟩ := Hom.exists_rep B
      subst e₁ e₂
      rw [Hom.reverse_mk] at h
      exact actsThroughTracks_of_middle (hA.isAscending rfl) (hB.isAscending rfl) h
    by_cases hkeep : ∀ y, f y ∈ connectedComponent y
    · rw [S.mapOf_ofDiffeo_eq_id (ofDiffeo_eq_id_of_homotopic hf
        (hact.homotopic_id hf hkeep)), Category.id_comp]
    push Not at hkeep
    obtain ⟨z₀, hz₀⟩ := hkeep
    obtain ⟨z, hz, hsh⟩ := exists_shared hA hB h hz₀
    have hs := hact.isOfType_zero (x := z) hz
    have hfc : ∀ {p q}, p ∈ connectedComponent q → f p ∈ connectedComponent (f q) := fun h =>
      (apply_mem_connectedComponent f.toHomeomorph).2 h
    have hyz : ∀ {y}, f y ∈ connectedComponent y →
        y ∉ connectedComponent z ∧ y ∉ connectedComponent (f z) := fun {y} hy =>
      have hy₁ : y ∉ connectedComponent z := fun hm => hz (mem_connectedComponent_trans
        (mem_connectedComponent_trans hm hy) (hfc (mem_connectedComponent_symm hm)))
      ⟨hy₁, fun hm => hy₁ ((apply_mem_connectedComponent f.toHomeomorph).1
        (mem_connectedComponent_trans hm hy))⟩
    rcases hsh with ⟨k, hk, hk'⟩ | ⟨m, hm, hm'⟩
    · -- the exchange keeps the first handle
      obtain ⟨τ, hτ, -, h₂, h₃, hτA⟩ :=
        hA.exists_exchange hk hk' hz hs (isOfType_zero_apply f hs)
      obtain ⟨hτr, -, hτV⟩ := el_comp_mapOf_of_comp (S := S) hA hτA
      have e := ih _ (hn ▸ natCard_moved_lt (g := τ.trans f)
        (fun y hy => by
          show f (τ y) ∈ connectedComponent y
          rwa [h₃ y (hyz hy).1 (hyz hy).2])
        ⟨f z, fun h' => hz ((apply_mem_connectedComponent f.toHomeomorph).1 h'), hfc h₂⟩)
        (f := τ.trans f) (hf := preserves_trans hτ hf)
        (by
          rw [← ofDiffeo_comp τ hτ f hf, Category.assoc]
          exact ((Category.assoc _ _ _).symm.trans (congrArg (fun x : K ⟶ L => CategoryStruct.comp x
            ((Hom.ofDiffeo f hf : L ⟶ L) ≫ B)) hτr)).trans h) rfl
      rwa [← mapOf_trans (S := S) τ hτ f hf, Category.assoc,
        ← Category.assoc (S.el (Piece.one c hA).reverse) (S.mapOf _ _), hτV] at e
    · -- the exchange keeps the second handle
      obtain ⟨τ, hτ, -, h₂, h₃, hτB⟩ :=
        hB.exists_exchange hm hm' hz hs (isOfType_zero_apply f hs)
      obtain ⟨-, hτV, -⟩ := el_comp_mapOf_of_comp (S := S) hB hτB
      have e := ih _ (hn ▸ natCard_moved_lt (g := f.trans τ)
        (fun y hy => mem_connectedComponent_trans
          (by show τ y ∈ _; rw [h₃ y (hyz hy).1 (hyz hy).2]; exact mem_connectedComponent)
          ((apply_mem_connectedComponent τ.toHomeomorph).2 hy))
        ⟨z, hz, h₂⟩)
        (f := f.trans τ) (hf := preserves_trans hf hτ)
        (by rw [← ofDiffeo_comp f hf τ hτ, Category.assoc, hτB, h]) rfl
      rwa [← mapOf_trans (S := S) f hf τ hτ, Category.assoc, hτV] at e

end StandardPieces

end BordismPresentation.Surgery
