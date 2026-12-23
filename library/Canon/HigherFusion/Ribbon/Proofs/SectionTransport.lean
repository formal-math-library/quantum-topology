import Canon.HigherFusion.Ribbon.Proofs.SectionPrism

/-!
# Transport of values along paths of frames

At a vertex of a picture a pseudosection on pictures carries the value before a family of paths of
frames is put in front to the value after.  These transports conjugate the isomorphisms between
vertices and are natural in morphisms of pseudosections.

## Main definitions

* `HigherFusion.PseudoSection.transport`: the transport at a vertex.

## Main results

* `HigherFusion.PseudoSection.edge_rotate`, `HigherFusion.PseudoSection.transport_naturality`
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- The increasing pair of two elements of an ordinal. -/
def pairHom {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) : Fin (1 + 1) →o Fin (n + 1) :=
  ⟨![i, j], Fin.monotone_iff_le_succ.2 fun x => by fin_cases x; exact h⟩

/-- The increasing triple of three elements of an ordinal. -/
def tripleHom {n : ℕ} {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) :
    Fin (2 + 1) →o Fin (n + 1) :=
  ⟨![i, j, k], Fin.monotone_iff_le_succ.2 fun x => by fin_cases x <;> assumption⟩

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : PictureCell}
  (φ ψ : PseudoSection (pictureSet X) (indexed M)) {e : BoxCell}

/-- The value at a point and a stage. -/
abbrev stagePoint (a : ParamPicture e X) (H : FramePath a.dim) (i : Fin (a.dim + 1)) (x : Fin 2) :
    ParamPicture e X :=
  a.prism H (OrderHom.const (Fin 1) i) (OrderHom.const (Fin 1) x)

/-- The isomorphism from a point and a stage to a later one. -/
def stageEdge (a : ParamPicture e X) (H : FramePath a.dim) {i j : Fin (a.dim + 1)} {x y : Fin 2}
    (h : i ≤ j) (h' : x ≤ y) :
    φ.read.obj (stagePoint a H i x) ≅ φ.read.obj (stagePoint a H j y) :=
  φ.prismEdge a H (pairHom h) (pairHom h')

/-- These isomorphisms compose. -/
theorem stageEdge_trans (a : ParamPicture e X) (H : FramePath a.dim)
    {i j k : Fin (a.dim + 1)} {x y z : Fin 2} (h : i ≤ j) (h' : j ≤ k) (g : x ≤ y) (g' : y ≤ z) :
    (φ.stageEdge a H h g).hom ≫ (φ.stageEdge a H h' g').hom =
      (φ.stageEdge a H (h.trans h') (g.trans g')).hom := by
  let f₀ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 1 by decide)
  let f₁ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (1 : Fin 3) ≤ 2 by decide)
  let f₂ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 2 by decide)
  have hc : ∀ {ρ ρ' : Fin (1 + 1) →o Fin (a.dim + 1)} {ε ε' : Fin (1 + 1) →o Fin 2}
      (hρ : ρ = ρ') (hε : ε = ε'), (φ.prismEdge a H ρ ε).hom =
        eqToHom (by rw [hρ, hε]) ≫ (φ.prismEdge a H ρ' ε').hom ≫
          eqToHom (by rw [hρ, hε]) := by
    rintro _ _ _ _ rfl rfl
    simp
  have e₀ : pairHom h = (tripleHom h h').comp f₀ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have e₁ : pairHom h' = (tripleHom h h').comp f₁ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have e₂ : pairHom (h.trans h') = (tripleHom h h').comp f₂ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have d₀ : pairHom g = (tripleHom g g').comp f₀ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have d₁ : pairHom g' = (tripleHom g g').comp f₁ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have d₂ : pairHom (g.trans g') = (tripleHom g g').comp f₂ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have collapse : ∀ {C : Cat.{v, u}} {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₂ : C} (p₀ : a₀ = b₀) (t : b₀ ⟶ b₁)
      (p₁ : b₁ = a₁) {b₁' : C} (q : a₁ = b₁') (t' : b₁' ⟶ b₂) (p₂ : b₂ = a₂) (r₀ : a₀ = c₀)
      (t'' : c₀ ⟶ c₂) (r₂ : c₂ = a₂) (s : b₁ = b₁') (u₀ : b₀ = c₀) (u₂ : c₂ = b₂),
      t ≫ eqToHom s ≫ t' = eqToHom u₀ ≫ t'' ≫ eqToHom u₂ →
      (eqToHom p₀ ≫ t ≫ eqToHom p₁) ≫ eqToHom q ≫ t' ≫ eqToHom p₂ =
        eqToHom r₀ ≫ t'' ≫ eqToHom r₂ := by
    intros _ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₂ p₀ t p₁ b₁' q t' p₂ r₀ t'' r₂ s u₀ u₂ h
    subst p₀ p₁ p₂ q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    rw [h]
  refine (congrArg₂ (· ≫ ·) (hc e₀ d₀) (hc e₁ d₁)).trans ((collapse _ _ _ _ _ _ _ _ _ _ _ _
    (φ.prismEdge_trans a H (tripleHom h h') (tripleHom g g') f₀ f₁ f₂ rfl rfl rfl)).trans
      (hc e₂ d₂).symm)

/-- At the first stage the point is the vertex. -/
theorem stagePoint_zero (a : ParamPicture e X) (H : FramePath a.dim) (i : Fin (a.dim + 1)) :
    stagePoint a H i 0 = a.vertex i :=
  congrArg (fun q => (ParamElement.ofPicture 0 (a.param.comp (OrderHom.const (Fin 1) i)) q :
      ParamPicture e X))
    (ParamElement.picture_eq (a.prismStart H (OrderHom.const (Fin 1) i))).symm

/-- At the last stage it is the vertex after the family. -/
theorem stagePoint_one (a : ParamPicture e X) (H : FramePath a.dim) (i : Fin (a.dim + 1)) :
    stagePoint a H i 1 = (a.rotate H).vertex i :=
  congrArg (fun q => (ParamElement.ofPicture 0 (a.param.comp (OrderHom.const (Fin 1) i)) q :
      ParamPicture e X))
    (ParamElement.picture_eq (a.prismEnd H (OrderHom.const (Fin 1) i))).symm

/-- The transport along a family of paths at a vertex. -/
def transport (a : ParamPicture e X) (H : FramePath a.dim) (i : Fin (a.dim + 1)) :
    φ.read.obj (a.vertex i) ≅ φ.read.obj ((a.rotate H).vertex i) :=
  eqToIso (congrArg φ.read.obj (stagePoint_zero a H i).symm) ≪≫
    φ.stageEdge a H (le_refl i) (show (0 : Fin 2) ≤ 1 by decide) ≪≫
      eqToIso (congrArg φ.read.obj (stagePoint_one a H i))

/-- At a constant stage the edge of a prism is that of the picture of the stage. -/
theorem stageEdge_of_hom (a b : ParamPicture e X) (H : FramePath a.dim) (x : Fin 2)
    {i j : Fin (a.dim + 1)} (h : i ≤ j)
    (f : b ⟶ a.prism H (pairHom h) (OrderHom.const (Fin (1 + 1)) x)) :
    (φ.stageEdge a H h (le_refl x)).hom =
      eqToHom (congrArg φ.read.obj
        ((a.prism_vertex H (pairHom h) (OrderHom.const (Fin (1 + 1)) x) 0).symm.trans
          (ParamElement.vertex_map f 0))) ≫
        (φ.edge b (f.reparam 0) (f.reparam 1)).hom ≫
          eqToHom (congrArg φ.read.obj
            ((ParamElement.vertex_map f 1).symm.trans
              (a.prism_vertex H (pairHom h) (OrderHom.const (Fin (1 + 1)) x) 1))) := by
  have hx : pairHom (le_refl x) = OrderHom.const (Fin (1 + 1)) x :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have hc : ∀ {ε ε' : Fin (1 + 1) →o Fin 2} (hε : ε = ε'), (φ.prismEdge a H (pairHom h) ε).hom =
      eqToHom (by rw [hε]) ≫ (φ.prismEdge a H (pairHom h) ε').hom ≫ eqToHom (by rw [hε]) := by
    rintro _ _ rfl
    simp
  have conj : ∀ {C : Cat.{v, u}} {x x₁ x₂ x₃ y y₁ y₂ y₃ : C} (p : x = x₁) (q : x₁ = x₂)
      (r : x₂ = x₃) (t : x₃ ⟶ y₃) (r' : y₃ = y₂) (q' : y₂ = y₁) (p' : y₁ = y) (c : x = x₃)
      (c' : y₃ = y) {w : x₂ ⟶ y₂}, w = eqToHom r ≫ t ≫ eqToHom r' →
        eqToHom p ≫ (eqToHom q ≫ w ≫ eqToHom q') ≫ eqToHom p' =
          eqToHom c ≫ t ≫ eqToHom c' := by
    intros _ x x₁ x₂ x₃ y y₁ y₂ y₃ p q r t r' q' p' c c' w hw
    subst p q p' q'
    simp [hw]
  exact (hc hx).trans (conj _
    (congrArg φ.read.obj
      (a.prism_vertex H (pairHom h) (OrderHom.const (Fin (1 + 1)) x) 0).symm) _ _ _
    (congrArg φ.read.obj
      (a.prism_vertex H (pairHom h) (OrderHom.const (Fin (1 + 1)) x) 1)) _ _ _
    (φ.edge_restrict f 0 1))

/-- The transports conjugate the isomorphisms between vertices, for an increasing pair. -/
theorem edge_rotate_of_le (a : ParamPicture e X) (H : FramePath a.dim) {i j : Fin (a.dim + 1)}
    (h : i ≤ j) :
    (φ.transport a H i).hom ≫ (φ.edge (a.rotate H) i j).hom =
      (φ.edge a i j).hom ≫ (φ.transport a H j).hom := by
  have h₀ := φ.stageEdge_of_hom a a H 0 h (a.prismStart H (pairHom h))
  have h₁ := φ.stageEdge_of_hom a (a.rotate H) H 1 h (a.prismEnd H (pairHom h))
  have d : (φ.stageEdge a H (le_refl i) (show (0 : Fin 2) ≤ 1 by decide)).hom ≫
      (φ.stageEdge a H h (le_refl 1)).hom =
        (φ.stageEdge a H h (le_refl 0)).hom ≫
          (φ.stageEdge a H (le_refl j) (show (0 : Fin 2) ≤ 1 by decide)).hom :=
    (φ.stageEdge_trans a H _ _ _ _).trans (φ.stageEdge_trans a H _ _ _ _).symm
  have conj : ∀ {C : Cat.{v, u}} {v₀ v₁ w₀ w₁ p₀ p₁ q₀ q₁ : C} (a₀ : v₀ = p₀) (t : p₀ ⟶ q₀)
      (b₀ : q₀ = w₀) (R : w₀ ⟶ w₁) (E : v₀ ⟶ v₁) (a₁ : v₁ = p₁) (t' : p₁ ⟶ q₁) (b₁ : q₁ = w₁)
      {S : p₀ ⟶ p₁} {S' : q₀ ⟶ q₁}
      (c₀ : p₀ = v₀) (c₁ : v₁ = p₁) (c₂ : q₀ = w₀) (c₃ : w₁ = q₁),
      S = eqToHom c₀ ≫ E ≫ eqToHom c₁ → S' = eqToHom c₂ ≫ R ≫ eqToHom c₃ → t ≫ S' = S ≫ t' →
        (eqToHom a₀ ≫ t ≫ eqToHom b₀) ≫ R = E ≫ eqToHom a₁ ≫ t' ≫ eqToHom b₁ := by
    intros _ v₀ v₁ w₀ w₁ p₀ p₁ q₀ q₁ a₀ t b₀ R E a₁ t' b₁ S S' c₀ c₁ c₂ c₃ hS hS' hd
    subst a₀ a₁ b₀ b₁ hS hS'
    simpa using hd
  exact conj (congrArg φ.read.obj (stagePoint_zero a H i).symm) _
    (congrArg φ.read.obj (stagePoint_one a H i)) _ _
    (congrArg φ.read.obj (stagePoint_zero a H j).symm) _
    (congrArg φ.read.obj (stagePoint_one a H j)) _ _ _ _ h₀ h₁ d

/-- **The transports conjugate the isomorphisms between vertices.** -/
theorem edge_rotate (a : ParamPicture e X) (H : FramePath a.dim) (i j : Fin (a.dim + 1)) :
    (φ.transport a H i).hom ≫ (φ.edge (a.rotate H) i j).hom =
      (φ.edge a i j).hom ≫ (φ.transport a H j).hom := by
  rcases le_total i j with h | h
  · exact φ.edge_rotate_of_le a H h
  · have := φ.edge_rotate_of_le a H h
    rw [← cancel_epi (φ.edge a j i).hom, reassoc_of% φ.edge_trans a j i j, φ.edge_self,
      Category.id_comp, ← reassoc_of% this, φ.edge_trans, φ.edge_self, Category.comp_id]

variable {φ ψ} in
/-- The transports are natural in morphisms of pseudosections. -/
theorem transport_naturality (f : φ ⟶ ψ) (a : ParamPicture e X) (H : FramePath a.dim)
    (i : Fin (a.dim + 1)) :
    (φ.transport a H i).hom ≫ (readHom f).app ((a.rotate H).vertex i) =
      (readHom f).app (a.vertex i) ≫ (ψ.transport a H i).hom := by
  have conj : ∀ {C : Cat.{v, u}} {F G : ParamPicture e X → C} (α : ∀ b, F b ⟶ G b)
      {x y x' y' : ParamPicture e X} (p : x = x') (q : y' = y) (t : F x' ⟶ F y')
      (t' : G x' ⟶ G y'), t ≫ α y' = α x' ≫ t' →
        (eqToHom (congrArg F p) ≫ t ≫ eqToHom (congrArg F q)) ≫ α y =
          α x ≫ eqToHom (congrArg G p) ≫ t' ≫ eqToHom (congrArg G q) := by
    intros _ F G α x y x' y' p q t t' h
    subst p q
    simpa using h
  refine conj (F := φ.read.obj) (G := ψ.read.obj) (readHom f).app (stagePoint_zero a H i).symm
    (stagePoint_one a H i) _ _ ?_
  exact conj (F := φ.read.obj) (G := ψ.read.obj) (readHom f).app
    (a.prism_vertex H (pairHom (le_refl i)) (pairHom (show (0 : Fin 2) ≤ 1 by decide)) 0).symm
    (a.prism_vertex H (pairHom (le_refl i)) (pairHom (show (0 : Fin 2) ≤ 1 by decide)) 1) _ _
    (edge_naturality f _ _ _)

end PseudoSection

end HigherFusion

end
