import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Extending homotopies with invertible sides

Let `E` be a quasicategory and let homotopies with invertible sides be given on a family of
simplicial sets over `Z`, agreeing where their images meet and ending in the restrictions of one
map `v : Z ⟶ E`. They extend to a homotopy on `Z` with invertible sides that ends in `v`.

## Main results

* `CobordismGeneral.Localisation.exists_desc_of_family`
* `CobordismGeneral.Localisation.exists_homotopy_extension`
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace CobordismGeneral.Localisation

variable {W Z E : SSet.{u}} {ι : Type v}

/-- Compatible maps on the pieces of a family give a map on every subcomplex that they cover. -/
theorem exists_desc_of_family {P : ι → SSet.{u}} (p : ∀ i, P i ⟶ W) (g : ∀ i, P i ⟶ E)
    (h : ∀ i j l (x : (P i).obj l) (y : (P j).obj l),
      (p i).app l x = (p j).app l y → (g i).app l x = (g j).app l y)
    (S : W.Subcomplex) (hS : ∀ l, ∀ w ∈ S.obj l, ∃ i x, (p i).app l x = w) :
    ∃ G : (S : SSet.{u}) ⟶ E, ∀ i l (x : (P i).obj l) (hx : (p i).app l x ∈ S.obj l),
      G.app l ⟨_, hx⟩ = (g i).app l x := by
  choose i x hx using hS
  refine ⟨{ app := fun l => ↾fun w => (g (i l w.1 w.2)).app l (x l w.1 w.2)
            naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun w => ?_ },
    fun j l y hy => h _ j l _ y (hx l _ hy)⟩
  change (g _).app l' (x l' (W.map θ w.1) _) = E.map θ ((g _).app l (x l w.1 w.2))
  rw [← NatTrans.naturality_apply]
  refine h _ _ _ _ _ ((hx l' _ _).trans ?_)
  rw [NatTrans.naturality_apply, hx l w.1 w.2]

/-- The edge of `Δ[1]` from `0` to `1`. -/
abbrev interval : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- A homotopy has invertible sides if its edge over every vertex is invertible. -/
def HasInvertibleSides (H : Δ[1] ⊗ Z ⟶ E) : Prop :=
  ∀ z : Z _⦋0⦌,
    E.IsInvertibleEdge (H.app _ (interval, Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z))

/-- A degenerate edge is invertible. -/
theorem isInvertibleEdge_map_const (X : SSet.{u}) (x : X _⦋0⦌) :
    X.IsInvertibleEdge (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :=
  ⟨(Edge.InvStruct.invStructId x).ofEq (by
    rw [Edge.id_edge, SimplicialObject.σ, show SimplexCategory.σ (0 : Fin 1) =
      SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 from Subsingleton.elim _ _]
    rfl)⟩

/-- A constant simplex determines its vertex. -/
theorem eq_of_map_const_eq (l : SimplexCategoryᵒᵖ) {w w' : Z _⦋0⦌}
    (h : Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op w =
      Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op w') : w = w' := by
  have := congrArg (fun z => Z.map (SimplexCategory.const ⦋0⦌ l.unop 0).op z) h
  change Z.map _ (Z.map _ w) = Z.map _ (Z.map _ w') at this
  rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
    show SimplexCategory.const ⦋0⦌ l.unop 0 ≫ SimplexCategory.const l.unop ⦋0⦌ 0 = 𝟙 _ from
      Subsingleton.elim _ _, op_id, Functor.map_id_apply, Functor.map_id_apply] at this

/-- A constant simplex at a vertex outside the images of a family is outside these images. -/
theorem app_ne_map_const {P : ι → SSet.{u}} (f : ∀ i, P i ⟶ Z) {w : Z _⦋0⦌}
    (hw : ∀ i x, (f i).app (op ⦋0⦌) x ≠ w) (i : ι) (l : SimplexCategoryᵒᵖ) (x : (P i).obj l) :
    (f i).app l x ≠ Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op w := by
  intro hx
  refine hw i ((P i).map (SimplexCategory.const ⦋0⦌ l.unop 0).op x) ?_
  rw [NatTrans.naturality_apply, hx, ← Functor.map_comp_apply, ← op_comp,
    show SimplexCategory.const ⦋0⦌ l.unop 0 ≫ SimplexCategory.const l.unop ⦋0⦌ 0 = 𝟙 _ from
      Subsingleton.elim _ _, op_id, Functor.map_id_apply]

/-- The images of a family, together with the constant simplices at the vertices outside them. -/
def imagesWithVertices {P : ι → SSet.{u}} (f : ∀ i, P i ⟶ Z) : Z.Subcomplex where
  obj l := {z | (∃ i x, (f i).app l x = z) ∨ ∃ w : {w : Z _⦋0⦌ //
    ∀ i x, (f i).app (op ⦋0⦌) x ≠ w}, Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op w.1 = z}
  map {l l'} θ z hz := by
    rcases hz with ⟨i, x, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨i, (P i).map θ x, NatTrans.naturality_apply (f i) θ x⟩
    · refine Or.inr ⟨w, ?_⟩
      rw [← Functor.map_comp_apply]
      exact congrArg (fun e => Z.map e w.1) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The constant vertex at a vertex is that vertex. -/
theorem map_const_zero (w : Z _⦋0⦌) :
    Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w = w := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- Every vertex lies in the images or is outside them. -/
theorem mem_imagesWithVertices {P : ι → SSet.{u}} (f : ∀ i, P i ⟶ Z) (w : Z _⦋0⦌) :
    w ∈ (imagesWithVertices f).obj (op ⦋0⦌) := by
  by_cases hw : ∀ i x, (f i).app (op ⦋0⦌) x ≠ w
  · exact Or.inr ⟨⟨w, hw⟩, map_const_zero w⟩
  · push Not at hw
    exact Or.inl hw

/-- The image of the cylinder over a vertex is the cylinder over the image of the vertex. -/
theorem whiskerLeft_app_interval {P : SSet.{u}} (f : P ⟶ Z) (y : P _⦋0⦌) :
    (Δ[1] ◁ f).app (op ⦋1⦌) (interval, P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) =
      (interval, Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (f.app _ y)) :=
  Prod.ext rfl (NatTrans.naturality_apply f (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y :)

/-- Homotopies with invertible sides on a family, ending in the restrictions of a map `v`, are a
map on the union of the end and of the cylinder over the images and the vertices outside them,
with invertible edges over all vertices. -/
theorem exists_cylinder_data {P : ι → SSet.{u}} (f : ∀ i, P i ⟶ Z) (h : ∀ i, Δ[1] ⊗ P i ⟶ E)
    (v : Z ⟶ E)
    (agree : ∀ i j l (t : (Δ[1] : SSet.{u}).obj l) (x : (P i).obj l) (y : (P j).obj l),
      (f i).app l x = (f j).app l y → (h i).app l (t, x) = (h j).app l (t, y))
    (top : ∀ i l (t : (Δ[1] : SSet.{u}).obj l) (x : (P i).obj l),
      (∀ k, stdSimplex.asOrderHom t k = 1) → (h i).app l (t, x) = v.app l ((f i).app l x))
    (inv : ∀ i, HasInvertibleSides (h i)) :
    ∃ G : (Subcomplex.unionProd Λ[1, 1] (imagesWithVertices f) : SSet.{u}) ⟶ E,
      (∀ i l (t : (Δ[1] : SSet.{u}).obj l) (x : (P i).obj l) hx,
        G.app l ⟨(t, (f i).app l x), hx⟩ = (h i).app l (t, x)) ∧
      (∀ l (t : (Δ[1] : SSet.{u}).obj l) (z : Z.obj l) hz,
        (∀ k, stdSimplex.asOrderHom t k = 1) → G.app l ⟨(t, z), hz⟩ = v.app l z) ∧
      ∀ (w : Z _⦋0⦌) hw,
        E.IsInvertibleEdge
          (G.app _ ⟨(interval, Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w), hw⟩) := by
  let V := {w : Z _⦋0⦌ // ∀ i x, (f i).app (op ⦋0⦌) x ≠ w}
  let toPoint : ∀ l : SimplexCategoryᵒᵖ, l.unop ⟶ ⦋0⦌ :=
    fun l => SimplexCategory.const l.unop ⦋0⦌ 0
  let Q : Option (ι ⊕ V) → SSet.{u}
    | none => Z
    | some (.inl i) => Δ[1] ⊗ P i
    | some (.inr _) => Δ[1]
  let p : ∀ j, Q j ⟶ Δ[1] ⊗ Z
    | none => lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z)
    | some (.inl i) => Δ[1] ◁ f i
    | some (.inr w) => lift (𝟙 Δ[1]) (SSet.const w.1)
  let g : ∀ j, Q j ⟶ E
    | none => v
    | some (.inl i) => h i
    | some (.inr w) => SSet.const (v.app _ w.1)
  have agree' : ∀ a b l (x : (Q a).obj l) (y : (Q b).obj l),
      (p a).app l x = (p b).app l y → (g a).app l x = (g b).app l y := by
    have hend : ∀ i l (x : (Q (some i)).obj l) (z : Z.obj l),
        (p (some i)).app l x = (p none).app l z → (g (some i)).app l x = v.app l z := by
      rintro (i | w) l x z e
      · obtain ⟨t, x⟩ := x
        obtain ⟨ht, rfl⟩ := Prod.mk.inj e
        exact top i l t x fun k => by rw [show t = _ from ht]; rfl
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e
        exact (NatTrans.naturality_apply v (toPoint l).op w.1).symm
    rintro (_ | a) (_ | b) l x y e
    · exact congrArg (v.app l) (congrArg Prod.snd e)
    · exact (hend b l y x e.symm).symm
    · exact hend a l x y e
    · rcases a with i | w <;> rcases b with j | w'
      · obtain ⟨t, x⟩ := x
        obtain ⟨t', y⟩ := y
        obtain ⟨ht, hz⟩ := Prod.mk.inj e
        obtain rfl : t = t' := ht
        exact agree i j l t x y hz
      · exact absurd (congrArg Prod.snd e) (app_ne_map_const f w'.2 i l x.2)
      · exact absurd (congrArg Prod.snd e).symm (app_ne_map_const f w.2 j l y.2)
      · exact congrArg (fun z => E.map (toPoint l).op z) (congrArg (v.app _)
          (eq_of_map_const_eq l (congrArg Prod.snd e)))
  have cover : ∀ l, ∀ y ∈ (Subcomplex.unionProd Λ[1, 1] (imagesWithVertices f)).obj l,
      ∃ j x, (p j).app l x = y := by
    rintro l ⟨t, z⟩ hy
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with (⟨i, x, hx⟩ | ⟨w, hw⟩) | ht
    · exact ⟨some (.inl i), (t, x), Prod.ext rfl hx⟩
    · exact ⟨some (.inr w), t, Prod.ext rfl hw⟩
    · exact ⟨none, z, Prod.ext
        (congrArg Subtype.val (InfinityCat.horn_one_one_eq ⟨t, ht⟩)).symm rfl⟩
  obtain ⟨G, hG⟩ :=
    exists_desc_of_family p g agree' (Subcomplex.unionProd Λ[1, 1] (imagesWithVertices f)) cover
  refine ⟨G, fun i l t x hx => hG (some (.inl i)) l (t, x) hx, fun l t z hz ht => ?_,
    fun w hx => ?_⟩
  · have e : (p none).app l z = (t, z) :=
      Prod.ext (stdSimplex.ext _ _ fun k => (ht k).symm) rfl
    have := hG none l z (e.symm ▸ hz)
    simp only [e] at this
    exact this
  · rcases mem_imagesWithVertices f w with ⟨i, y, rfl⟩ | ⟨w', hw'⟩
    · have e : (p (some (.inl i))).app (op ⦋1⦌) _ = _ := whiskerLeft_app_interval (f i) y
      have := hG (some (.inl i)) _ _ (e.symm ▸ hx)
      simp only [e] at this
      rw [this]
      exact inv i y
    · obtain rfl : w'.1 = w := (map_const_zero w'.1).symm.trans hw'
      exact (hG (some (.inr w')) _ interval hx).symm ▸ isInvertibleEdge_map_const E (v.app _ w'.1)

/-- Homotopies with invertible sides on a family over `Z`, agreeing where they meet and ending in
the restrictions of `v`, extend to a homotopy with invertible sides on `Z` that ends in `v`. -/
theorem exists_homotopy_extension [E.Quasicategory] {P : ι → SSet.{u}} (f : ∀ i, P i ⟶ Z)
    (h : ∀ i, Δ[1] ⊗ P i ⟶ E) (v : Z ⟶ E)
    (agree : ∀ i j l (t : (Δ[1] : SSet.{u}).obj l) (x : (P i).obj l) (y : (P j).obj l),
      (f i).app l x = (f j).app l y → (h i).app l (t, x) = (h j).app l (t, y))
    (top : ∀ i l (t : (Δ[1] : SSet.{u}).obj l) (x : (P i).obj l),
      (∀ k, stdSimplex.asOrderHom t k = 1) → (h i).app l (t, x) = v.app l ((f i).app l x))
    (inv : ∀ i, HasInvertibleSides (h i)) :
    ∃ H : Δ[1] ⊗ Z ⟶ E, (∀ i, (Δ[1] ◁ f i) ≫ H = h i) ∧
      (∀ l (t : (Δ[1] : SSet.{u}).obj l) (z : Z.obj l),
        (∀ k, stdSimplex.asOrderHom t k = 1) → H.app l (t, z) = v.app l z) ∧
      HasInvertibleSides H := by
  obtain ⟨G, hh, hv, hside⟩ := exists_cylinder_data f h v agree top inv
  have hA := mem_imagesWithVertices f
  have side : ∀ (w : Z _⦋0⦌)
      (x : (Subcomplex.unionProd Λ[1, 1] (imagesWithVertices f) : SSet.{u}) _⦋1⦌),
      x.1 = (interval, Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w) →
        E.IsInvertibleEdge (G.app _ x) := by
    rintro w ⟨_, hx⟩ rfl
    exact hside w hx
  obtain ⟨H, hH⟩ := SSet.EdgeExtension.exists_extension hA G fun n b _ _ x hx₀ hx₁ hx₂ => by
    refine side (Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b) x
      (Prod.ext (stdSimplex.ext _ _ fun k => ?_) ?_)
    · fin_cases k
      exacts [hx₀, hx₁]
    · rw [hx₂]
      exact (congrArg (fun e => Z.map (Quiver.Hom.op e) b)
        (show SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1)) =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))
          by ext; rfl)).trans (Z.map_comp_apply _ _ _)
  have hval : ∀ l (x : (Subcomplex.unionProd Λ[1, 1] (imagesWithVertices f) : SSet.{u}).obj l),
      H.app l x.1 = G.app l x := fun l x => congrArg (fun φ => φ.app l x) hH
  have hmem : ∀ l (t : (Δ[1] : SSet.{u}).obj l) (z : Z.obj l), z ∈ (imagesWithVertices f).obj l →
      (t, z) ∈ (Subcomplex.unionProd Λ[1, 1] (imagesWithVertices f)).obj l :=
    fun l t z hz => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hz)
  refine ⟨H, fun i => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x' => ?_,
    fun l t z ht => ?_, fun z => ?_⟩
  · obtain ⟨t, x⟩ := x'
    exact (hval l ⟨(t, (f i).app l x), hmem l t _ (Or.inl ⟨i, x, rfl⟩)⟩).trans (hh i l t x _)
  · have h' : t ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj l := by
      obtain rfl : t = (((SSet.const InfinityCat.hornOneVertex :
          Z ⟶ (Λ[1, 1] : SSet.{u})).app l z).1 : (Δ[1] : SSet.{u}).obj l) :=
        stdSimplex.ext _ _ fun k => ht k
      exact ((SSet.const InfinityCat.hornOneVertex : Z ⟶ (Λ[1, 1] : SSet.{u})).app l z).2
    exact (hval l ⟨(t, z), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h')⟩).trans
      (hv l t z _ ht)
  · exact (hval _ ⟨_, hmem _ _ _ ((imagesWithVertices f).map _ (hA z))⟩).symm ▸ side z _ rfl

end CobordismGeneral.Localisation
