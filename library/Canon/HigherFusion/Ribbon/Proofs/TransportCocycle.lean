import Canon.HigherFusion.Ribbon.Proofs.SectionTransport

/-!
# Transports compose

The transports of a pseudosection on pictures along paths of frames restrict, are trivial along
the constant path, and compose along products of paths.

## Main results

* `HigherFusion.PseudoSection.transport_restrict`, `HigherFusion.PseudoSection.transport_one`
* `HigherFusion.PseudoSection.transport_mul`: the transports along two paths compose to the one
  along their product.
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

namespace FramePath

variable {l m : ℕ}

/-- Pullback preserves products. -/
theorem comap_mul (f : Fin (m + 1) →o Fin (l + 1)) (p q : FramePath l) :
    (p * q).comap f = p.comap f * q.comap f :=
  rfl

/-- Pullback along the identity does nothing. -/
theorem comap_id (p : FramePath l) : p.comap OrderHom.id = p :=
  ext_of_frame (ContinuousMap.ext fun y => congrArg (fun s => p.frame (s, y.2))
    (ExtSimplex.map_id y.1))

/-- Two pullbacks are one. -/
theorem comap_comap {k : ℕ} (g : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (l + 1))
    (p : FramePath l) : (p.comap f).comap g = p.comap (f.comp g) :=
  ext_of_frame (ContinuousMap.ext fun y => congrArg (fun s => p.frame (s, y.2))
    (ExtSimplex.map_comp g f y.1).symm)

/-- The constant family is one factor less. -/
theorem one_mul' (p : FramePath l) : 1 * p = p :=
  ext_of_frame (one_mul p.frame)

/-- The constant family is one factor less. -/
theorem mul_one' (p : FramePath l) : p * 1 = p :=
  ext_of_frame (mul_one p.frame)

/-- The contraction of the constant family is constant. -/
theorem contract_of_one (a : C(ExtSimplex m, ExtSimplex l)) (u : C(ExtSimplex m, unitInterval)) :
    (1 : FramePath l).contract a u = 1 :=
  ext_of_frame (ContinuousMap.ext fun y => (contractStages_apply 1 a u y.1 y.2).trans (by
    change frameRetraction 1 _ = 1
    exact frameRetraction_rotationMatrix 1 _))

end FramePath

namespace ParamElement

variable {e : BoxCell} {X : PictureCell}

/-- Restrictions of pictures restrict the pictures after a family of paths. -/
def rotateHom {a b : ParamPicture e X} (f : a ⟶ b) (H : FramePath a.dim) :
    a.rotate H ⟶ b.rotate (H.comap f.reparam) where
  reparam := f.reparam
  param_eq := f.param_eq
  element_eq := element_eq_of _ _ _ <| by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.picture)
      (FramePath.toPicture_comp_picture (paramOp a.param b.param f.reparam f.param_eq) H)).trans
      ((Category.assoc _ _ _).trans ?_))
    exact congrArg (FramePath.picture (J := e.cell.restrictParam b.param) (H.comap f.reparam) ≫ ·)
      (picture_eq f)

/-- A family after a family is their product. -/
theorem rotate_rotate (a : ParamPicture e X) (p q : FramePath a.dim) :
    (a.rotate q).rotate p = a.rotate (q * p) :=
  congrArg (fun r => (ParamElement.ofPicture a.dim (a.param) r : ParamPicture e X))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.picture)
      (FramePath.picture_comp (J := e.cell.restrictParam a.param) p q)))

/-- A restriction after a family is the pulled back family after the restriction. -/
theorem rotate_restrict (a : ParamPicture e X) (H : FramePath a.dim) {n : ℕ}
    (δ : Fin (n + 1) →o Fin (a.dim + 1)) :
    (a.rotate H).restrict δ = (a.restrict δ).rotate (H.comap δ) :=
  congrArg (fun q => (ParamElement.ofPicture n (a.param.comp δ) q : ParamPicture e X))
    (picture_eq (rotateHom (a.restrictHom δ) H))

/-- A prism is a restriction after the stages of the contraction. -/
theorem prism_eq_rotate (a : ParamPicture e X) (H : FramePath a.dim) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2) :
    a.prism H ρ ε = (a.restrict ρ).rotate (H.contract (FramePath.simplexMap ρ)
      (FramePath.stage ε)) :=
  rfl

/-- A part of the product of two staged families, as a restriction. -/
theorem rotate_restrict_mul (a : ParamPicture e X) {n k : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (K : FramePath n) (δ : Fin (k + 1) →o Fin (n + 1))
    {ρ' : Fin (k + 1) →o Fin (a.dim + 1)} (hρ : ρ.comp δ = ρ') {r : FramePath k}
    (hr : r = K.comap δ) :
    (a.restrict ρ').rotate r = ((a.restrict ρ).rotate K).restrict δ := by
  subst hρ hr
  exact ((rotate_restrict (a.restrict ρ) K δ).trans
    (congrArg (fun q => (ofPicture k (a.param.comp (ρ.comp δ))
        (FramePath.picture (J := e.cell.restrictParam (a.param.comp (ρ.comp δ))) (K.comap δ) ≫ q) :
          ParamPicture e X))
      (ParamElement.map_paramOp_comp (h := rfl) (h' := rfl) (h'' := rfl) a.picture))).symm

/-- A prism after a family is the product after the restriction. -/
theorem rotate_prism (a : ParamPicture e X) (p q : FramePath a.dim) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2) :
    (a.rotate q).prism p ρ ε = (a.restrict ρ).rotate
      (q.comap ρ * p.contract (FramePath.simplexMap ρ) (FramePath.stage ε)) := by
  have key : ∀ (b : ParamPicture e X) (hb : b = (a.restrict ρ).rotate (q.comap ρ))
      (r : FramePath b.dim) (r' : FramePath n) (_ : r ≍ r'),
      b.rotate r = (a.restrict ρ).rotate (q.comap ρ * r') := by
    rintro _ rfl r r' h
    obtain rfl : r = r' := eq_of_heq h
    exact rotate_rotate (a.restrict ρ) r (q.comap ρ)
  exact key _ (rotate_restrict a q ρ) _ _ HEq.rfl

end ParamElement

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : PictureCell}
  (φ : PseudoSection (pictureSet X) (indexed M)) {e : BoxCell}

/-- A transport is the isomorphism of the vertices of the prism at its vertex. -/
theorem transport_conjugate_edge (a : ParamPicture e X) (H : FramePath a.dim)
    (i : Fin (a.dim + 1)) :
    Conjugate (φ.transport a H i).hom (φ.edge (a.prism H (pairHom (le_refl i))
      (pairHom (show (0 : Fin 2) ≤ 1 by decide))) 0 1).hom :=
  (Conjugate.sandwich (congrArg φ.read.obj (stagePoint_zero a H i).symm)
      (congrArg φ.read.obj (stagePoint_one a H i))).trans
    (Conjugate.sandwich
      (congrArg φ.read.obj (a.prism_vertex H (pairHom (le_refl i))
        (pairHom (show (0 : Fin 2) ≤ 1 by decide)) 0).symm)
      (congrArg φ.read.obj (a.prism_vertex H (pairHom (le_refl i))
        (pairHom (show (0 : Fin 2) ≤ 1 by decide)) 1)))

/-- **Transports restrict.** -/
theorem transport_restrict {a b : ParamPicture e X} (f : a ⟶ b) (H : FramePath a.dim)
    (k : Fin (b.dim + 1)) :
    Conjugate (φ.transport b (H.comap f.reparam) k).hom
      (φ.transport a H (f.reparam k)).hom := by
  refine (φ.transport_conjugate_edge b _ k).trans
    (Conjugate.trans ?_ (φ.transport_conjugate_edge a H _).symm)
  have hp : f.reparam.comp (pairHom (le_refl k)) = pairHom (le_refl (f.reparam k)) :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  exact φ.edge_conjugate_congr ((ParamElement.prism_restrict f H (pairHom (le_refl k))
    (pairHom (show (0 : Fin 2) ≤ 1 by decide))).trans
      (congrArg (fun ρ => a.prism H ρ (pairHom (show (0 : Fin 2) ≤ 1 by decide))) hp)) rfl rfl

/-- A transport at a vertex is that of the family pulled back to the vertex. -/
theorem transport_vertex (a : ParamPicture e X) (H : FramePath a.dim) (k : Fin (a.dim + 1))
    {r : FramePath 0} (hr : H.comap (OrderHom.const (Fin 1) k) = r) :
    Conjugate (φ.transport (a.vertex k) r (0 : Fin 1)).hom (φ.transport a H k).hom := by
  subst hr
  exact φ.transport_restrict (a.vertexHom k) H (0 : Fin 1)

/-- **The transport along the constant family is trivial.** -/
theorem transport_one (a : ParamPicture e X) (i : Fin (a.dim + 1)) :
    Conjugate (φ.transport a 1 i).hom (𝟙 (φ.read.obj (a.vertex i))) := by
  refine (φ.transport_conjugate_edge a 1 i).trans ?_
  let f : a ⟶ a.prism 1 (pairHom (le_refl i)) (pairHom (show (0 : Fin 2) ≤ 1 by decide)) :=
    { reparam := pairHom (le_refl i)
      param_eq := rfl
      element_eq := ParamElement.element_eq_of _ _ _ ((congrArg (· ≫ _) ((congrArg
          (FramePath.picture
        (J := e.cell.restrictParam (a.param.comp (pairHom (le_refl i)))))
          (FramePath.contract_of_one _ _)).trans FramePath.picture_one)).trans
            (Category.id_comp _)).symm }
  exact (φ.edge_conjugate_of_hom f 0 1).trans (Conjugate.of_eq (φ.edge_self a i))

/-- A transport whose prism is a restriction is an isomorphism between vertices. -/
theorem transport_conjugate_of_prism {b c : ParamPicture e X} (r : FramePath b.dim)
    (j : Fin (b.dim + 1)) (δ : Fin (1 + 1) →o Fin (c.dim + 1))
    (h : b.prism r (pairHom (le_refl j)) (pairHom (show (0 : Fin 2) ≤ 1 by decide)) =
      c.restrict δ) :
    Conjugate (φ.transport b r j).hom (φ.edge c (δ 0) (δ 1)).hom :=
  ((φ.transport_conjugate_edge b r j).trans (φ.edge_conjugate_congr h rfl rfl)).trans
    (φ.edge_conjugate_of_hom (c.restrictHom δ) 0 1)

/-- The map of the triangle of two stages to one of them. -/
def stageFirst : Fin (2 + 1) →o Fin 2 :=
  ⟨![0, 1, 1], Fin.monotone_iff_le_succ.2 fun x => by fin_cases x <;> decide⟩

/-- The map of the triangle of two stages to the other. -/
def stageSecond : Fin (2 + 1) →o Fin 2 :=
  ⟨![0, 0, 1], Fin.monotone_iff_le_succ.2 fun x => by fin_cases x <;> decide⟩

/-- **The transports along two paths compose to the one along their product.** -/
theorem transport_mul (a : ParamPicture e X) (p q : FramePath a.dim) (i : Fin (a.dim + 1)) :
    Conjugate ((φ.transport a q i).hom ≫ (φ.transport (a.rotate q) p i).hom)
      (φ.transport a (q * p) i).hom := by
  let ρ : Fin (2 + 1) →o Fin (a.dim + 1) := OrderHom.const _ i
  let c : ParamPicture e X := a.restrict ρ
  let hc : a ⟶ c := a.restrictHom ρ
  let K : FramePath 2 := q.contract (FramePath.simplexMap ρ) (FramePath.stage stageFirst) *
    p.contract (FramePath.simplexMap ρ) (FramePath.stage stageSecond)
  have hK : ∀ {n : ℕ} (δ : Fin (n + 1) →o Fin (2 + 1)), K.comap δ =
      q.contract (FramePath.simplexMap (ρ.comp δ)) (FramePath.stage (stageFirst.comp δ)) *
        p.contract (FramePath.simplexMap (ρ.comp δ)) (FramePath.stage (stageSecond.comp δ)) :=
    fun δ => by
      rw [FramePath.comap_mul, FramePath.contract_comap, FramePath.contract_comap,
        FramePath.simplexMap_comp, FramePath.stage_comp, FramePath.stage_comp]
  have at0 : ∀ {n : ℕ}, ∀ r : FramePath a.dim,
      r.contract (FramePath.simplexMap (OrderHom.const (Fin (n + 1)) i))
        (FramePath.stage (OrderHom.const (Fin (n + 1)) 0)) = 1 := fun r => by
    rw [FramePath.stage_const, if_neg (by decide), FramePath.contract_zero]
  have at1 : ∀ {n : ℕ}, ∀ r : FramePath a.dim,
      r.contract (FramePath.simplexMap (OrderHom.const (Fin (n + 1)) i))
        (FramePath.stage (OrderHom.const (Fin (n + 1)) 1)) =
          r.comap (OrderHom.const (Fin (n + 1)) i) := fun r => by
    rw [FramePath.stage_const, if_pos rfl, FramePath.contract_one]
  let δ₀₁ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 1 by decide)
  let δ₁₂ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (1 : Fin 3) ≤ 2 by decide)
  have hρ : ∀ {n : ℕ} (δ : Fin (n + 1) →o Fin (2 + 1)), ρ.comp δ = OrderHom.const _ i :=
    fun _ => rfl
  have hp : pairHom (le_refl i) = OrderHom.const (Fin (1 + 1)) i :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have h01 : pairHom (show (0 : Fin 2) ≤ 1 by decide) = stageFirst.comp δ₀₁ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have h01' : stageSecond.comp δ₀₁ = OrderHom.const _ 0 :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have h12 : pairHom (show (0 : Fin 2) ≤ 1 by decide) = stageSecond.comp δ₁₂ :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have h12' : stageFirst.comp δ₁₂ = OrderHom.const _ 1 :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have first : Conjugate (φ.transport a q i).hom
      (φ.edge (c.rotate K) (0 : Fin 3) (1 : Fin 3)).hom := by
    refine φ.transport_conjugate_of_prism (c := c.rotate K) q i δ₀₁ ?_
    rw [hp, h01, ParamElement.prism_eq_rotate]
    exact a.rotate_restrict_mul ρ K δ₀₁ (hρ δ₀₁)
      (by rw [hK, hρ, h01', at0, FramePath.mul_one'])
  have second : Conjugate (φ.transport (a.rotate q) p i).hom
      (φ.edge (c.rotate K) (1 : Fin 3) (2 : Fin 3)).hom := by
    refine φ.transport_conjugate_of_prism (b := a.rotate q) (c := c.rotate K) p i δ₁₂ ?_
    refine ((congrArg₂ (fun r t => (a.rotate q).prism p r t) hp h12).trans
      (a.rotate_prism p q _ _)).trans (a.rotate_restrict_mul ρ K δ₁₂ (hρ δ₁₂) ?_)
    rw [hK, hρ, h12', at1]
  have d0 : K.comap (OrderHom.const (Fin 1) (0 : Fin 3)) = 1 := by
    rw [hK]
    exact (congrArg₂ (· * ·) (at0 (n := 0) q) (at0 (n := 0) p)).trans (FramePath.mul_one' _)
  have d2 : K.comap (OrderHom.const (Fin 1) (2 : Fin 3)) =
      (q * p).comap (OrderHom.const (Fin 1) i) := by
    rw [hK]
    exact congrArg₂ (· * ·) (at1 (n := 0) q) (at1 (n := 0) p)
  have T0 : Conjugate (φ.transport c K (0 : Fin 3)).hom
      (𝟙 (φ.read.obj ((c.vertex (0 : Fin 3)).vertex (0 : Fin 1)))) :=
    (φ.transport_vertex c K (0 : Fin 3) d0).symm.trans
      (φ.transport_one (c.vertex (0 : Fin 3)) (0 : Fin 1))
  have T2 : Conjugate (φ.transport c K (2 : Fin 3)).hom (φ.transport a (q * p) i).hom :=
    (φ.transport_vertex c K (2 : Fin 3) d2).symm.trans
      (φ.transport_restrict (hc ≫ c.vertexHom (2 : Fin 3)) (q * p) (0 : Fin 1))
  have ec : Conjugate (φ.edge c (0 : Fin 3) (2 : Fin 3)).hom (𝟙 (φ.read.obj (a.vertex i))) :=
    (φ.edge_conjugate_of_hom hc (0 : Fin 3) (2 : Fin 3)).trans
      (Conjugate.of_eq (φ.edge_self a i))
  have sum : Conjugate (φ.edge (c.rotate K) (0 : Fin 3) (2 : Fin 3)).hom
      (φ.transport a (q * p) i).hom :=
    (T0.id_comp _).symm.trans ((Conjugate.of_eq (φ.edge_rotate c K (0 : Fin 3) (2 : Fin 3))).trans
      ((ec.id_comp _).trans T2))
  exact (first.comp second).trans
    ((Conjugate.of_eq (φ.edge_trans (c.rotate K) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3))).trans sum)

end PseudoSection

end HigherFusion

end
