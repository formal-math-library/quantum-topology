/-
Chains of invertible 2-cells.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Start
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.SymmetricMonoidal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.TrivialFibration
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence

/-!
# Chains of invertible 2-cells

The part of a row of a bicategory with the chains of invertible 2-cells as morphisms contains the
equivalences of the row, and it is equivalent to the row at `[0]`.

## Main results

* `ComparisonTheorems.TCPresentation.rlp_start`: the start of chains of invertible 2-cells is a trivial
  fibration.
* `ComparisonTheorems.TCPresentation.mem_invertibleEdges_of_isInvertibleEdge`: the equivalences of a row
  are chains of invertible 2-cells.
* `ComparisonTheorems.TCPresentation.innerFibration_invertibleRow_ι`: the inclusion is an inner fibration.
-/

open CategoryTheory Simplicial SSet Opposite Bicategory Published2.DuskinNerve stdSimplex
open Published.HigherCategory.ChainCategory (hcomp)

universe w v u w'

namespace ComparisonTheorems.TCPresentation

section

variable {C : Type u} [Category.{v} C] {q : ℕ} {F G : Fin (q + 1) ⥤ C}

/-- The arrows of a chain are invertible. -/
def IsInvertibleChain (F : Fin (q + 1) ⥤ C) : Prop :=
  ∀ ⦃i j : Fin (q + 1)⦄ (f : i ⟶ j), IsIso (F.map f)

/-- Transformations out of a chain of isomorphisms are determined by their start. -/
theorem IsInvertibleChain.hom_ext (hF : IsInvertibleChain F) {α β : F ⟶ G}
    (h : α.app 0 = β.app 0) : α = β := by
  ext i
  have := hF (homOfLE (Fin.zero_le i))
  rw [← cancel_epi (F.map (homOfLE (Fin.zero_le i))), α.naturality, β.naturality, h]

/-- An isomorphism of the starts of chains of isomorphisms extends to the chains. -/
theorem IsInvertibleChain.exists_iso (hF : IsInvertibleChain F) (hG : IsInvertibleChain G)
    (θ : F.obj 0 ≅ G.obj 0) : ∃ θ' : F ≅ G, θ'.hom.app 0 = θ.hom := by
  have := fun i => hF (homOfLE (Fin.zero_le i))
  have := fun i => hG (homOfLE (Fin.zero_le i))
  refine ⟨NatIso.ofComponents (fun i => (asIso (F.map (homOfLE (Fin.zero_le i)))).symm ≪≫ θ ≪≫
    asIso (G.map (homOfLE (Fin.zero_le i)))) fun {i j} f => ?_, ?_⟩
  · have hF' : F.map (homOfLE (Fin.zero_le i)) ≫ F.map f = F.map (homOfLE (Fin.zero_le j)) :=
      (F.map_comp _ _).symm
    have hG' : G.map (homOfLE (Fin.zero_le i)) ≫ G.map f = G.map (homOfLE (Fin.zero_le j)) :=
      (G.map_comp _ _).symm
    rw [← cancel_epi (F.map (homOfLE (Fin.zero_le i)))]
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc, hG',
      reassoc_of% hF', IsIso.hom_inv_id_assoc]
  · simp

end

variable {B : Type u} [Bicategory.{w, v} B] {q : ℕ}

/-- Chains of isomorphisms compose. -/
theorem IsInvertibleChain.hcomp {x y z : B} {F : Fin (q + 1) ⥤ (x ⟶ y)} {G : Fin (q + 1) ⥤ (y ⟶ z)}
    (hF : IsInvertibleChain F) (hG : IsInvertibleChain G) : IsInvertibleChain (hcomp F G) :=
  fun _ _ f => by
    have := hF f
    have := hG f
    dsimp only [Published.HigherCategory.ChainCategory.hcomp]
    infer_instance

variable (B q) in
/-- The edges of the row at `[q]` given by chains of invertible 2-cells. -/
def invertibleEdges : Set ((duskinNerve (Chains B ⦋q⦌)) _⦋1⦌) :=
  {E | IsInvertibleChain (C := _ ⟶ _) (Diagram.map E edge₁)}

/-- The edge of a morphism of chains lies in `invertibleEdges` exactly if all arrows of this chain
of 2-cells are invertible. -/
theorem cellEdge_mem_invertibleEdges {x y : Chains B ⦋q⦌} {F : x ⟶ y} :
    cellEdge F ∈ invertibleEdges B q ↔ IsInvertibleChain (C := x.as ⟶ y.as) F :=
  Iff.rfl

/-- Chains isomorphic to chains of isomorphisms are chains of isomorphisms. -/
theorem IsInvertibleChain.of_iso {C : Type*} [Category C] {F G : Fin (q + 1) ⥤ C}
    (hF : IsInvertibleChain F) (θ : F ≅ G) : IsInvertibleChain G := fun _ _ f => by
  have := hF f
  rw [← NatIso.naturality_1 θ f]
  infer_instance

/-- Every triangle of the row at `[q]` is a transformation of chains. -/
theorem exists_chain_triangle (t : (duskinNerve (Chains B ⦋q⦌)) _⦋2⦌) :
    ∃ (x y z : Chains B ⦋q⦌) (F : x ⟶ y) (G : y ⟶ z) (H : x ⟶ z) (θ : F ≫ G ≅ H),
      cellTriangle θ = t :=
  ⟨_, _, _, _, _, _, _, cellTriangle_comp t⟩

/-- The chains of isomorphisms are closed under composition. -/
theorem comp_mem_invertibleEdges (t : (duskinNerve (Chains B ⦋q⦌)) _⦋2⦌)
    (h₂ : (duskinNerve (Chains B ⦋q⦌)).δ 2 t ∈ invertibleEdges B q)
    (h₀ : (duskinNerve (Chains B ⦋q⦌)).δ 0 t ∈ invertibleEdges B q) :
    (duskinNerve (Chains B ⦋q⦌)).δ 1 t ∈ invertibleEdges B q := by
  obtain ⟨x, y, z, F, G, H, θ, rfl⟩ := exists_chain_triangle t
  obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
  rw [k₂] at h₂
  rw [k₀] at h₀
  rw [k₁]
  exact IsInvertibleChain.of_iso (h₂.hcomp h₀) θ

/-- The degenerate edge of an object is its identity. -/
theorem σ_cellVertex {B : Type u} [Bicategory.{w, v} B] (x : B) :
    (duskinNerve B).σ 0 (cellVertex x) = cellEdge (𝟙 x) := by
  obtain ⟨s, hs⟩ := cellEdge_id x
  have : cellVertex x = s := (δ_zero_cellEdge (𝟙 x)).symm.trans
    ((congrArg ((duskinNerve B).δ 0) hs).trans ((duskinNerve B).δ_comp_σ_self_apply (i := 0) s))
  rw [this, hs]

/-- The degenerate edges are chains of isomorphisms. -/
theorem σ_mem_invertibleEdges (x : (duskinNerve (Chains B ⦋q⦌)) _⦋0⦌) :
    (duskinNerve (Chains B ⦋q⦌)).σ 0 x ∈ invertibleEdges B q := by
  obtain ⟨x, rfl⟩ := exists_cellVertex_eq x
  rw [σ_cellVertex]
  exact fun _ _ _ => inferInstanceAs (IsIso (𝟙 (𝟙 x.as)))

variable (B q) in
/-- The part of the row at `[q]` with the chains of invertible 2-cells as morphisms. -/
abbrev invertibleRow : (duskinNerve (Chains B ⦋q⦌)).Subcomplex :=
  InfinityCat.edgeSubcomplex _ (invertibleEdges B q)

instance : Quasicategory (invertibleRow B q : SSet.{max u v w}) :=
  InfinityCat.quasicategory_edgeSubcomplex _ comp_mem_invertibleEdges

/-- The vertices of a row lie in its invertible part. -/
theorem vertex_mem_invertibleRow (x : (duskinNerve (Chains B ⦋q⦌)) _⦋0⦌) :
    x ∈ (invertibleRow B q).obj (op ⦋0⦌) := fun e => by
  obtain rfl : e = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  exact σ_mem_invertibleEdges x

/-- The edges of the invertible part are the chains of isomorphisms. -/
theorem edge_mem_invertibleRow_iff {e : (duskinNerve (Chains B ⦋q⦌)) _⦋1⦌} :
    e ∈ (invertibleRow B q).obj (op ⦋1⦌) ↔ e ∈ invertibleEdges B q :=
  ⟨InfinityCat.edge_mem_of_mem_edgeSubcomplex, fun h => InfinityCat.edge_mem_edgeSubcomplex
    (x := ⟨_, vertex_mem_invertibleRow _⟩) (y := ⟨_, vertex_mem_invertibleRow _⟩) (.mk' e) h⟩

variable (B q) in
/-- The start of chains of isomorphisms is a trivial fibration. -/
theorem rlp_start :
    (MorphismProperty.monomorphisms SSet.{max u v w}).rlp
      ((invertibleRow B q).ι ≫ (chainNerve B).map (start q).op) := by
  refine rlp_of_triangles (B := Chains B ⦋0⦌) _ (fun y => ?_) (fun x y t h₁ h₀ => ?_)
    (fun a b c t hab hac hbc h₂ h₀ h₁ => ?_) (fun s s' h h' => ?_)
    fun s s' h => Subtype.ext (ext_of_faces fun j => congrArg Subtype.val (h j))
  · obtain ⟨x, rfl⟩ := exists_cellVertex_eq y
    exact ⟨⟨_, vertex_mem_invertibleRow _⟩, chainNerve_map_cellVertex (B := B) (start q) x⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ : ∃ x', x' = x := ⟨_, rfl⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ : ∃ y', y' = y := ⟨_, rfl⟩
    obtain ⟨x, rfl⟩ := exists_cellVertex_eq x
    obtain ⟨y, rfl⟩ := exists_cellVertex_eq y
    obtain ⟨F, rfl⟩ := exists_cellEdge_eq
      (h₁.trans (chainNerve_map_cellVertex (B := B) (start q) x))
      (h₀.trans (chainNerve_map_cellVertex (B := B) (start q) y))
    let F' : (show Chains B ⦋q⦌ from x) ⟶ y := (Functor.const _).obj (F.obj 0)
    refine ⟨⟨cellEdge F', edge_mem_invertibleRow_iff.2
      fun _ _ _ => inferInstanceAs (IsIso (𝟙 (F.obj 0)))⟩, Subtype.ext (δ_one_cellEdge F'),
        Subtype.ext (δ_zero_cellEdge F'), ?_⟩
    exact (chainNerve_map_cellEdge (B := B) (start q) F').trans
      (congrArg cellEdge (ComposableArrows.ext₀ rfl))
  · have hab := congrArg Subtype.val hab
    have hac := congrArg Subtype.val hac
    have hbc := congrArg Subtype.val hbc
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨c, hc⟩ := c
    obtain ⟨x, hx⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋q⦌)).δ 1 a)
    obtain ⟨y, hy⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋q⦌)).δ 0 a)
    obtain ⟨z, hz⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋q⦌)).δ 0 b)
    obtain ⟨F, rfl⟩ := exists_cellEdge_eq hx.symm hy.symm
    obtain ⟨G, rfl⟩ := exists_cellEdge_eq (hab.symm.trans hy.symm) hz.symm
    obtain ⟨H, rfl⟩ := exists_cellEdge_eq (hac.symm.trans hx.symm) (hbc.symm.trans hz.symm)
    obtain ⟨θ, rfl⟩ := exists_cellTriangle_eq
      (h₂.trans (chainNerve_map_cellEdge (B := B) (start q) F))
      (h₀.trans (chainNerve_map_cellEdge (B := B) (start q) G))
      (h₁.trans (chainNerve_map_cellEdge (B := B) (start q) H))
    have hF := cellEdge_mem_invertibleEdges.1 (edge_mem_invertibleRow_iff.1 ha)
    have hG := cellEdge_mem_invertibleEdges.1 (edge_mem_invertibleRow_iff.1 hb)
    have hH := cellEdge_mem_invertibleEdges.1 (edge_mem_invertibleRow_iff.1 hc)
    obtain ⟨θ', hθ'⟩ := (hF.hcomp hG).exists_iso hH (Iso.app (C := Fin 1) θ 0)
    obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle (B := Chains B ⦋q⦌) (f := F) (g := G) (h := H) θ'
    refine ⟨⟨cellTriangle (B := Chains B ⦋q⦌) (f := F) (g := G) (h := H) θ',
      InfinityCat.mem_edgeSubcomplex_of_faces _ fun i => ?_⟩, Subtype.ext k₂, Subtype.ext k₀,
        Subtype.ext k₁, ?_⟩
    · fin_cases i
      · exact k₀ ▸ hb
      · exact k₁ ▸ hc
      · exact k₂ ▸ ha
    · refine (chainNerve_map_cellTriangle (B := B) (start q) _).trans
        (congrArg cellTriangle (Iso.ext (NatTrans.ext (funext fun i => ?_))))
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      exact hθ'
  · have h₂ := congrArg Subtype.val (h 2)
    have h₀ := congrArg Subtype.val (h 0)
    have h₁ := congrArg Subtype.val (h 1)
    obtain ⟨s, hs⟩ := s
    obtain ⟨s', hs'⟩ := s'
    obtain ⟨x, y, z, F, G, H, θ, rfl⟩ := exists_chain_triangle s
    obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
    obtain ⟨θ', rfl⟩ := exists_cellTriangle_eq (h₂.symm.trans k₂) (h₀.symm.trans k₀)
      (h₁.symm.trans k₁)
    obtain ⟨-, -, -, -, -, -, e⟩ := heq_of_cellTriangle_eq
      ((chainNerve_map_cellTriangle (B := B) (start q) θ).symm.trans
        (h'.trans (chainNerve_map_cellTriangle (B := B) (start q) θ')))
    have hF := cellEdge_mem_invertibleEdges.1 (edge_mem_invertibleRow_iff.1
      ((congrArg (· ∈ (invertibleRow B q).obj (op ⦋1⦌)) k₂).mp
        ((invertibleRow B q).map (SimplexCategory.δ 2).op hs)))
    have hG := cellEdge_mem_invertibleEdges.1 (edge_mem_invertibleRow_iff.1
      ((congrArg (· ∈ (invertibleRow B q).obj (op ⦋1⦌)) k₀).mp
        ((invertibleRow B q).map (SimplexCategory.δ 0).op hs)))
    exact Subtype.ext (congrArg cellTriangle (Iso.ext ((hF.hcomp hG).hom_ext
      (congrArg (fun η : (Chains.restrict (start q) x.as z.as).obj (hcomp F G) ≅
        (Chains.restrict (start q) x.as z.as).obj H => η.hom.app 0) (eq_of_heq e)))))

/-- A chain of 2-cells with an inverse is a chain of isomorphisms. -/
theorem isInvertibleChain_of_inverse {x y : B} {F : Fin (q + 1) ⥤ (x ⟶ y)}
    {G : Fin (q + 1) ⥤ (y ⟶ x)} (α : hcomp F G ≅ (Functor.const _).obj (𝟙 x))
    (β : hcomp G F ≅ (Functor.const _).obj (𝟙 y)) : IsInvertibleChain F := fun i j f => by
  have := fun i => isEquivalence_postcomposing (β.app i) (α.app i) x
  have h : IsIso (F.map f ▷ G.obj i ≫ F.obj j ◁ G.map f) :=
    IsInvertibleChain.of_iso (q := q) (fun _ _ _ => inferInstanceAs (IsIso (𝟙 (𝟙 x)))) α.symm f
  have h' : IsIso (F.obj i ◁ G.map f ≫ F.map f ▷ G.obj j) :=
    whisker_exchange (F.map f) (G.map f) ▸ h
  have hm : IsSplitMono (F.map f ▷ G.obj i) :=
    .mk' ⟨F.obj j ◁ G.map f ≫ inv (F.map f ▷ G.obj i ≫ F.obj j ◁ G.map f), by
      rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have he : IsSplitEpi (F.map f ▷ G.obj j) :=
    .mk' ⟨inv (F.obj i ◁ G.map f ≫ F.map f ▷ G.obj j) ≫ F.obj i ◁ G.map f, by
      rw [Category.assoc, IsIso.inv_hom_id]⟩
  have := (((postcomposing x y x).obj (G.obj i)).isSplitMono_iff (F.map f)).1 hm
  have := (((postcomposing x y x).obj (G.obj j)).isSplitEpi_iff (F.map f)).1 he
  exact isIso_of_epi_of_isSplitMono _

/-- The equivalences of a row are chains of isomorphisms. -/
theorem mem_invertibleEdges_of_isInvertibleEdge {x y : (duskinNerve (Chains B ⦋q⦌)) _⦋0⦌}
    {e : Edge x y} (he : InfinityCat.IsInvertibleEdge e) : e.edge ∈ invertibleEdges B q := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := he
  obtain ⟨x, rfl⟩ := exists_cellVertex_eq x
  obtain ⟨y, rfl⟩ := exists_cellVertex_eq y
  obtain ⟨F, hF⟩ := exists_cellEdge_eq e.src_eq e.tgt_eq
  obtain ⟨G, hG⟩ := exists_cellEdge_eq g.src_eq g.tgt_eq
  obtain ⟨L, hL⟩ := exists_cellEdge_eq l.src_eq l.tgt_eq
  obtain ⟨α, -⟩ := exists_cellTriangle_eq (c.d₂.trans hF.symm) (c.d₀.trans hG.symm)
    (c.d₁.trans (σ_cellVertex x))
  obtain ⟨β, -⟩ := exists_cellTriangle_eq (d.d₂.trans hL.symm) (d.d₀.trans hF.symm)
    (d.d₁.trans (σ_cellVertex y))
  rw [← hF]
  exact isInvertibleChain_of_inverse (compIsoId β α) β

variable (B q) in
/-- The inclusion of the invertible part of a row is an inner fibration. -/
theorem innerFibration_invertibleRow_ι : InnerFibration (invertibleRow B q).ι :=
  innerFibration_of_triangles _ fun a b t _ h₂ h₀ =>
    have ha := InfinityCat.edge_mem_of_mem_edgeSubcomplex a.2
    have hb := InfinityCat.edge_mem_of_mem_edgeSubcomplex b.2
    ⟨⟨t, InfinityCat.mem_edgeSubcomplex_of_faces _ fun i => by
      fin_cases i
      · exact h₀ ▸ b.2
      · exact edge_mem_invertibleRow_iff.2 (comp_mem_invertibleEdges t (h₂ ▸ ha) (h₀ ▸ hb))
      · exact h₂ ▸ a.2⟩, Subtype.ext h₂, Subtype.ext h₀, rfl⟩

end ComparisonTheorems.TCPresentation
