import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# Simplicial spaces of path components

A map of simplicial spaces that is levelwise an inclusion of path components is injective on
arrows of the homotopy categories. It reflects composition when the triangles with sides in the
image are in the image, and completeness when moreover the invertible arrows between objects of
the image are.

## Main results

* `CobordismLow.DimensionTwo.DualPart.hoArrow_map_injective`
* `CobordismLow.DimensionTwo.DualPart.exists_hoArrow_lift`, `isComposite_of_map`
* `CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_of_componentInclusion`
* `CobordismLow.DimensionTwo.DualPart.isAdjunctionCell_of_componentInclusion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory  CobordismLow.DualLink

namespace CobordismLow.DimensionTwo.DualPart

/-- An inclusion of path components of a Kan complex is injective on path components. -/
theorem injective_mapπ₀_of_componentInclusion {A X : SSet.{u}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) [SSet.KanComplex X] : Function.Injective (SSet.mapπ₀ i) := by
  intro a b h
  obtain ⟨a, rfl⟩ := a.mk_surjective
  obtain ⟨b, rfl⟩ := b.mk_surjective
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨c, hc⟩ := hi.mem_range e.edge (SimplexCategory.δ 1) ⟨a, e.src_eq.symm⟩
  exact SSet.π₀.sound
    { edge := c
      src_eq := hi.injective _ ((NatTrans.naturality_apply i _ c).trans
        ((congrArg (X.map _) hc).trans e.src_eq))
      tgt_eq := hi.injective _ ((NatTrans.naturality_apply i _ c).trans
        ((congrArg (X.map _) hc).trans e.tgt_eq)) }

/-- A point followed by a map is the constant map at the image. -/
theorem symm_comp_eq_const {A X : SSet.{u}} (t : A _⦋0⦌) (k : A ⟶ X) :
    SSet.yonedaEquiv.symm t ≫ k = SSet.const (k.app (op ⦋0⦌) t) := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]

/-- The first projection of an induced map of homotopy fibre products, on points. -/
theorem fst_map_app {A B Z A' B' Z' : SSet.{u}} {f : A ⟶ Z} {g : B ⟶ Z} {f' : A' ⟶ Z'}
    {g' : B' ⟶ Z'} (α : A ⟶ A') (β : B ⟶ B') (γ : Z ⟶ Z') (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') (t : (hoPullback f g) _⦋0⦌) :
    (hoPullback.fst f' g').app (op ⦋0⦌) ((hoPullback.map α β γ hf hg).app (op ⦋0⦌) t) =
      α.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) t) :=
  congrArg (fun k : hoPullback f g ⟶ A' => k.app (op ⦋0⦌) t) (hoPullback.map_fst α β γ hf hg)

variable {X X' : SimplicialObject SSet.{u}} {φ : X' ⟶ X}
  (hφ : ∀ l, IsComponentInclusion (φ.app l)) (hK : ∀ n : ℕ, SSet.KanComplex (X _⦋n⦌))

/-- The arrows whose ends lie in the image. -/
def ContainsArrows (φ : X' ⟶ X) : Prop :=
  ∀ e : (X _⦋1⦌) _⦋0⦌, edgeSource X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
    edgeTarget X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
    e ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))

/-- The triangles whose sides lie in the image are in the image. -/
def ContainsTriangles (φ : X' ⟶ X) : Prop :=
  ∀ t : (X _⦋2⦌) _⦋0⦌,
    (∀ j : Fin 3, (X.δ j).app (op ⦋0⦌) t ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))) →
    t ∈ Set.range ((φ.app (op ⦋2⦌)).app (op ⦋0⦌))

include hK in
/-- The spaces of arrows are Kan complexes. -/
theorem kanComplex_mapSpace (x y : (X _⦋0⦌) _⦋0⦌) : SSet.KanComplex (mapSpace X x y) := by
  have := hK 1
  have := hK 0
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

include hφ in
/-- The spaces of arrows are included by inclusions of path components. -/
theorem isComponentInclusion_mapSpace_map (x y : (X' _⦋0⦌) _⦋0⦌) :
    IsComponentInclusion (mapSpace.map φ x y) :=
  (hφ _).hoPullback_map (.of_isIso (𝟙 _)) ((hφ _).tensorHom (hφ _)) _ _

include hφ hK in
/-- An inclusion of components is injective on arrows of homotopy categories. -/
theorem hoArrow_map_injective :
    Function.Injective (HoArrow.map φ : HoArrow X' → HoArrow X) := by
  intro u v h
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  obtain rfl : x = x' := (hφ _).injective _ (congrArg HoArrow.src h)
  obtain rfl : y = y' := (hφ _).injective _ (congrArg HoArrow.tgt h)
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have := kanComplex_mapSpace hK ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)
  obtain rfl : c = c' :=
    injective_mapπ₀_of_componentInclusion (isComponentInclusion_mapSpace_map hφ x y) h'
  rfl

/-- The projections of a point of a homotopy fibre product have images in one path component. -/
theorem π₀_fst_eq_π₀_snd {A B Z : SSet.{u}} {f : A ⟶ Z} {g : B ⟶ Z}
    (t : (hoPullback f g) _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (g.app (op ⦋0⦌) ((hoPullback.snd f g).app (op ⦋0⦌) t)) := by
  have h : ∀ {W : SSet.{u}} (k : hoPullback f g ⟶ W),
      SSet.yonedaEquiv.symm t ≫ k = SSet.const (k.app (op ⦋0⦌) t) := fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨SSet.yonedaEquiv.symm t ≫ hoPullback.path f g,
      (by rw [Category.assoc, ← hoPullback.condition₀, h, NatTrans.comp_app_apply] :
        (SSet.yonedaEquiv.symm t ≫ hoPullback.path f g) ≫ pathSpace.ev Z 0 =
          SSet.const (f.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) t))),
      (by rw [Category.assoc, ← hoPullback.condition₁, h, NatTrans.comp_app_apply] :
        (SSet.yonedaEquiv.symm t ≫ hoPullback.path f g) ≫ pathSpace.ev Z 1 =
          SSet.const (g.app (op ⦋0⦌) ((hoPullback.snd f g).app (op ⦋0⦌) t)))⟩
  exact SSet.π₀.sound e

include hφ in
/-- The representing points of arrows between objects of the image have their ends in the
image. -/
theorem mem_range_ends {x y : (X' _⦋0⦌) _⦋0⦌}
    (t : (mapSpace X ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)) _⦋0⦌) :
    edgeSource X ((hoPullback.fst _ _).app (op ⦋0⦌) t) ∈
        Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ∧
      edgeTarget X ((hoPullback.fst _ _).app (op ⦋0⦌) t) ∈
        Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  have h := π₀_fst_eq_π₀_snd t
  constructor
  · refine ((hφ _).mem_range_of_π₀_eq ((π₀_mk_app_eq (fst _ _) h).trans ?_)).2 ⟨x, rfl⟩
    rw [← NatTrans.comp_app_apply, lift_fst]
    exact congrArg SSet.π₀.mk (const_app_vertex _ _)
  · refine ((hφ _).mem_range_of_π₀_eq ((π₀_mk_app_eq (snd _ _) h).trans ?_)).2 ⟨y, rfl⟩
    rw [← NatTrans.comp_app_apply, lift_snd]
    exact congrArg SSet.π₀.mk (const_app_vertex _ _)

include hφ in
/-- A class whose representing point lies in the image comes from a class. -/
theorem exists_mapπ₀_eq {x y : (X' _⦋0⦌) _⦋0⦌}
    (t : (mapSpace X ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)) _⦋0⦌)
    (ht : (hoPullback.fst _ _).app (op ⦋0⦌) t ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    ∃ c, SSet.mapπ₀ (mapSpace.map φ x y) c = SSet.π₀.mk t := by
  have h : ∀ {W : SSet.{u}} (k : mapSpace X _ _ ⟶ W),
      SSet.yonedaEquiv.symm t ≫ k = SSet.const (k.app (op ⦋0⦌) t) := fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨a, ha⟩ := ht
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback (hφ _)
    (.of_isIso (𝟙 (Δ[0] : SSet.{u}))) ((hφ _).tensorHom (hφ _))
    (f' := lift (X'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (g' := lift (SSet.const x) (SSet.const y))
    (by ext : 1 <;> simp) (by ext : 1 <;> simp [SSet.const_comp])
    (SSet.yonedaEquiv.symm t)
    (fun s => ⟨a, ha.trans (const_app_vertex _ s).symm |>.trans
      (congrArg (fun k : Δ[0] ⟶ X _⦋1⦌ => k.app (op ⦋0⦌) s) (h _)).symm⟩)
    (fun s => ⟨_, rfl⟩)
  exact ⟨SSet.π₀.mk (SSet.yonedaEquiv ψ), (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))))⟩

include hφ in
/-- An arrow between objects of the image comes from an arrow, if the image contains them all. -/
theorem exists_hoArrow_lift (hcart : ContainsArrows φ) (u : HoArrow X) {x y : (X' _⦋0⦌) _⦋0⦌}
    (hs : u.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : u.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    ∃ v : HoArrow X', v.src = x ∧ v.tgt = y ∧ v.map φ = u := by
  obtain ⟨a, b, c⟩ := u
  change a = _ at hs
  change b = _ at ht
  subst hs ht
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c', hc'⟩ := exists_mapπ₀_eq hφ t
    (hcart _ (mem_range_ends hφ t).1 (mem_range_ends hφ t).2)
  exact ⟨⟨x, y, c'⟩, rfl, rfl, congrArg (fun w => (⟨_, _, w⟩ : HoArrow X)) hc'⟩

include hφ hK in
/-- Composition is reflected, if the triangles with sides in the image are in it. -/
theorem isComposite_of_map (htri : ContainsTriangles φ) {u v w : HoArrow X'}
    (h : HoArrow.IsComposite (u.map φ) (v.map φ) (w.map φ)) : HoArrow.IsComposite u v w := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨x, y, a⟩ := u
  obtain ⟨y', z, b⟩ := v
  obtain ⟨x', z', c⟩ := w
  obtain rfl : y = y' := (hφ _).injective _ h₁
  obtain rfl : x = x' := ((hφ _).injective _ h₂).symm
  obtain rfl : z = z' := ((hφ _).injective _ h₃).symm
  obtain ⟨x₁, y₁, z₁, a', b', c', ⟨t, ht₁, ht₂, ht₃⟩, e₁, e₂, e₃⟩ := h
  obtain ⟨rfl, e₁⟩ := Sigma.mk.inj e₁
  obtain ⟨rfl, e₁⟩ := Sigma.mk.inj (eq_of_heq e₁)
  obtain ⟨-, e₂⟩ := Sigma.mk.inj e₂
  obtain ⟨rfl, e₂⟩ := Sigma.mk.inj (eq_of_heq e₂)
  obtain ⟨-, e₃⟩ := Sigma.mk.inj e₃
  obtain ⟨-, e₃⟩ := Sigma.mk.inj (eq_of_heq e₃)
  replace ht₁ := ht₁.trans (eq_of_heq e₁).symm
  replace ht₂ := ht₂.trans (eq_of_heq e₂).symm
  replace ht₃ := ht₃.trans (eq_of_heq e₃).symm
  have side : ∀ {p q : (X' _⦋0⦌) _⦋0⦌} (κ : SSet.π₀ (mapSpace X' p q))
      (s : (mapSpace X ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) p) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) q)) _⦋0⦌),
      SSet.π₀.mk s = SSet.mapπ₀ (mapSpace.map φ p q) κ →
      (hoPullback.fst _ _).app (op ⦋0⦌) s ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) := by
    intro p q κ s hs
    obtain ⟨r, rfl⟩ := κ.mk_surjective
    rw [SSet.mapπ₀_mk] at hs
    refine ((hφ _).mem_range_of_π₀_eq (π₀_mk_app_eq (hoPullback.fst _ _) hs)).2
      ⟨(hoPullback.fst _ _).app (op ⦋0⦌) r, ?_⟩
    exact (congrArg (fun k : mapSpace X' p q ⟶ X _⦋1⦌ => k.app (op ⦋0⦌) r)
      (hoPullback.map_fst ..)).symm
  obtain ⟨a₀, ha₀⟩ := htri ((hoPullback.fst _ _).app (op ⦋0⦌) t) fun j => by
    match j with
    | 0 => exact (fst_map_app _ _ _ _ _ t) ▸ side b _ ht₂
    | 1 => exact (fst_map_app _ _ _ _ _ t) ▸ side c _ ht₃
    | 2 => exact (fst_map_app _ _ _ _ _ t) ▸ side a _ ht₁
  have hs' : SSet.yonedaEquiv.symm t ≫ hoPullback.fst _ _ =
      SSet.const ((φ.app (op ⦋2⦌)).app (op ⦋0⦌) a₀) :=
    (symm_comp_eq_const t _).trans (congrArg SSet.const ha₀.symm)
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback (hφ _)
    (.of_isIso (𝟙 (Δ[0] : SSet.{u}))) ((hφ _).tensorHom ((hφ _).tensorHom (hφ _)))
    (f' := lift (X'.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X'.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X'.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
    (g' := lift (SSet.const x) (lift (SSet.const y) (SSet.const z)))
    (by ext <;> simp) (by ext <;> simp [SSet.const_comp])
    (SSet.yonedaEquiv.symm t) (fun s => ⟨a₀, (const_app_vertex _ s).symm.trans
      (congrArg (fun k : Δ[0] ⟶ X _⦋2⦌ => k.app (op ⦋0⦌) s) hs').symm⟩) (fun s => ⟨_, rfl⟩)
  obtain ⟨s, rfl⟩ : ∃ s, (compSpace.map φ x y z).app (op ⦋0⦌) s = t :=
    ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩
  have back : ∀ {p q : (X' _⦋0⦌) _⦋0⦌} (κ : SSet.π₀ (mapSpace X' p q))
      (P : compSpace X' x y z ⟶ mapSpace X' p q)
      (P' : compSpace X _ _ _ ⟶ mapSpace X _ _),
      compSpace.map φ x y z ≫ P' = P ≫ mapSpace.map φ p q →
      SSet.π₀.mk (P'.app (op ⦋0⦌) ((compSpace.map φ x y z).app (op ⦋0⦌) s)) =
        SSet.mapπ₀ (mapSpace.map φ p q) κ →
      SSet.π₀.mk (P.app (op ⦋0⦌) s) = κ := by
    intro p q κ P P' e hs
    have := kanComplex_mapSpace hK ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) p)
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) q)
    refine injective_mapπ₀_of_componentInclusion (isComponentInclusion_mapSpace_map hφ p q)
      (Eq.trans ?_ hs)
    rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← e, NatTrans.comp_app_apply]
  exact ⟨x, y, z, a, b, c, ⟨s, back a _ _ (compSpace.map_first φ x y z) ht₁,
    back b _ _ (compSpace.map_second φ x y z) ht₂,
    back c _ _ (compSpace.map_composite φ x y z) ht₃⟩, rfl, rfl, rfl⟩

/-- The representing point of an invertible arrow is invertible. -/
theorem isInvertible_of_isIso_arrow (hK : ∀ n : ℕ, SSet.KanComplex (X _⦋n⦌))
    {x y : (X _⦋0⦌) _⦋0⦌} (t : (mapSpace X x y) _⦋0⦌)
    (h : HoArrow.IsIso (⟨x, y, SSet.π₀.mk t⟩ : HoArrow X)) :
    IsInvertible X ((hoPullback.fst _ _).app (op ⦋0⦌) t) := by
  obtain ⟨⟨v, x₁, y₁, z₁, u₁, v₁, w₁, hc₁, h₁, rfl, h₁'⟩,
    ⟨v', x₂, y₂, z₂, u₂, v₂, w₂, hc₂, rfl, h₂, h₂'⟩⟩ := h
  cases h₁
  cases h₁'
  cases h₂
  cases h₂'
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, e⟩ :=
    mapSpace.exists_eq_pathPoint X (SSet.yonedaEquiv.symm t)
  have ha : (hoPullback.fst _ _).app (op ⦋0⦌) t = a := by
    have hfst := congrArg (· ≫ hoPullback.fst _ _) e
    simp only [mapSpace.pathPoint, hoPullback.mk_fst] at hfst
    exact eq_of_const_eq ((symm_comp_eq_const t _).symm.trans hfst)
  obtain rfl : t = SSet.yonedaEquiv (mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁) := by
    rw [← e, Equiv.apply_symm_apply]
  rw [ha]
  exact (isInvertible_iff_pathPoint X hK a p q hp₀ hp₁ hq₀ hq₁).2 ⟨⟨v₁, hc₁⟩, ⟨u₂, hc₂⟩⟩

include hφ hK in
/-- Invertibility is reflected, if triangles with sides in the image and invertible arrows
between objects of the image are in it. -/
theorem isInvertible_of_map (hX : IsSegalSpace X) (htri : ContainsTriangles φ)
    (hinv : ∀ e, IsInvertible X e → edgeSource X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
      edgeTarget X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
      e ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)))
    {e : (X' _⦋1⦌) _⦋0⦌} (h : IsInvertible X ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e)) :
    IsInvertible X' e := by
  have hi := (HoArrow.isIso_ofEdge_iff _).2 h
  rw [← HoArrow.map_ofEdge] at hi
  refine (HoArrow.isIso_ofEdge_iff e).1 ?_
  generalize HoArrow.ofEdge e = u at hi ⊢
  obtain ⟨v, hv⟩ := hi.1
  have key : ∀ {w : HoArrow X} {p q : (X' _⦋0⦌) _⦋0⦌}, w.IsIso →
      w.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) p → w.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) q →
      ∃ w₀ : HoArrow X', w₀.map φ = w := by
    intro w p q hw hs ht
    obtain ⟨a, b, c⟩ := w
    change a = _ at hs
    change b = _ at ht
    subst hs ht
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨c', hc'⟩ := exists_mapπ₀_eq hφ t
      (hinv _ (isInvertible_of_isIso_arrow hK t hw)
        (mem_range_ends hφ t).1 (mem_range_ends hφ t).2)
    exact ⟨⟨p, q, c'⟩, congrArg (fun w => (⟨_, _, w⟩ : HoArrow X)) hc'⟩
  obtain ⟨hi₂, hi₁⟩ := isComposite_swap hX hi hv
  obtain ⟨g, rfl⟩ := key hi₁ (p := u.tgt) (q := u.src)
    (hv.endpoints.1.symm.trans (HoArrow.tgt_map _ _))
    (hv.endpoints.2.2.symm.trans (HoArrow.src_map _ _))
  refine ⟨⟨g, isComposite_of_map hφ hK htri ?_⟩, ⟨g, isComposite_of_map hφ hK htri ?_⟩⟩
  · rw [HoArrow.map_id_arrow, ← HoArrow.src_map]
    exact hv
  · rw [HoArrow.map_id_arrow, ← HoArrow.tgt_map]
    exact hi₂

include hφ in
/-- A simplicial space of path components of a complete Segal space is complete, if it is a Segal
space, triangles with sides in it are in it, and so are the invertible arrows between its
objects. -/
theorem isCompleteSegalSpace_of_componentInclusion (hX : IsCompleteSegalSpace X)
    (hX' : IsSegalSpace X') (htri : ContainsTriangles φ)
    (hinv : ∀ e, IsInvertible X e → edgeSource X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
      edgeTarget X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
      e ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    IsCompleteSegalSpace X' := by
  have hK := hX.1.1
  refine ⟨hX', ?_⟩
  have := hK 0
  have := kanComplex_invSpace hK
  let g : (invSpace X' : SSet.{u}) ⟶ (invSpace X : SSet.{u}) :=
    SSet.Subcomplex.lift ((invSpace X').ι ≫ φ.app (op ⦋1⦌)) (range_le_invSpace _ fun s =>
      (isInvertible_of_mem_invSpace s.2).map φ)
  have hg : IsComponentInclusion g := by
    refine ⟨fun l a b h => Subtype.ext ((hφ _).injective l (congrArg Subtype.val h)), ?_⟩
    rintro m ⟨s, hs⟩ v ⟨⟨a, ha⟩, e⟩
    obtain ⟨a', rfl⟩ := (hφ _).mem_range s v ⟨a, congrArg Subtype.val e⟩
    refine ⟨⟨a', fun i => isInvertible_of_map hφ hK hX.1 htri hinv ?_⟩, rfl⟩
    rw [NatTrans.naturality_apply]
    exact hs i
  refine (hφ (op ⦋0⦌)).isWeakEquivalence hg (f := toInvSpace X) ?_ ?_ hX.2
  · refine (cancel_mono (invSpace X).ι).1 ?_
    simp only [g, Category.assoc, SSet.Subcomplex.lift_ι, toInvSpace_ι, toInvSpace_ι_assoc]
    exact φ.naturality (SimplexCategory.σ 0).op
  · rintro x ⟨⟨a, ha⟩, e⟩
    refine ⟨(X'.δ 0).app (op ⦋0⦌) a, ?_⟩
    have h := congrArg Subtype.val e
    change (φ.app (op ⦋1⦌)).app (op ⦋0⦌) a = (X.σ 0).app (op ⦋0⦌) x at h
    rw [← NatTrans.comp_app_apply]
    have := congrArg (fun k : X' _⦋1⦌ ⟶ X _⦋0⦌ => k.app (op ⦋0⦌) a)
      (φ.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    refine this.trans ?_
    rw [NatTrans.comp_app_apply, h]
    exact (congrArg (fun k : X _⦋0⦌ ⟶ X _⦋0⦌ => k.app (op ⦋0⦌) x) (X.δ_comp_σ_self (i := 0)) :)

/-- A map of bisimplicial spaces that is levelwise an inclusion of path components, and in the
rows of edges and triangles contains the arrows and composition witnesses, reflects adjunction
cells. -/
theorem isAdjunctionCell_of_componentInclusion
    {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}
    (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))
    (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (harr : ∀ a, ContainsArrows (ψ.app a)) (htri : ∀ a, ContainsTriangles (ψ.app a))
    {ω : levelPoint Y' 4} (h : AdmitsAdjoints.IsAdjunctionCell Y (mapPoint ψ ω)) :
    AdmitsAdjoints.IsAdjunctionCell Y' ω := by
  refine (unitCounitCell_iff_adjunctionArrows ω).2 ?_
  obtain ⟨A', B', C', D', T₁, T₂, hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA,
    hB, hC, hD, hu, hv, ⟨z₁, hz, hz'⟩, ⟨z₂, hw, hw'⟩⟩ :=
    (unitCounitCell_iff_adjunctionArrows _).1 h
  simp only [mapPoint, triangleOf_map] at hAs hAt hBs hBt hCs hCt hDs hDt hTs hTt
  simp only [mapPoint, edgeOf_map] at hA hB hC hD hz' hw'
  have k : ∀ a (n : ℕ), SSet.KanComplex ((Y.obj a) _⦋n⦌) := fun a n => hY a _
  have inj : ∀ a, Function.Injective (HoArrow.map (ψ.app a)) := fun a =>
    hoArrow_map_injective (hψ a) (k a)
  obtain ⟨A, Aa, Az, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) A' hAs hAt
  obtain ⟨B, Ba, Bz, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) B' hBs hBt
  obtain ⟨C, Ca, Cz, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) C' hCs hCt
  obtain ⟨D, Da, Dz, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) D' hDs hDt
  obtain ⟨T, Ta, Tz, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) T₁ hTs hTt
  obtain ⟨T', Ua, Uz, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) T₂
    (x := triangleOf Y' ω 2 3 4) (y := triangleOf Y' ω 0 1 2)
    (hT.endpoints.1.symm.trans hTt) (hT'.endpoints.1.trans hTs)
  have hδ : ∀ (u : HoArrow (Y' _⦋2⦌)) (i : Fin 3),
      (u.map (ψ.app (op ⦋2⦌))).map (Y.δ i) = (u.map (Y'.δ i)).map (ψ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op ψ (SimplexCategory.δ i) u
  have hσ : ∀ u : HoArrow (Y' _⦋1⦌),
      ((u.map (ψ.app (op ⦋1⦌))).map (Y.δ 1)).map (Y.σ 0) =
        ((u.map (Y'.δ 1)).map (Y'.σ 0)).map (ψ.app (op ⦋1⦌)) := fun u =>
    (congrArg (HoArrow.map (Y.σ 0)) (HoArrow.map_map_op ψ (SimplexCategory.δ 1) u :
      (u.map (ψ.app (op ⦋1⦌))).map (Y.δ 1) = (u.map (Y'.δ 1)).map (ψ.app (op ⦋0⦌)))).trans
      (HoArrow.map_map_op ψ (SimplexCategory.σ 0) _)
  rw [hδ] at hA hB hC hD
  simp only [hδ, hσ] at hu hv hz hw hz' hw'
  obtain ⟨z, -, -, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) z₁
    (x := (A.map (Y'.δ 1)).src) (y := (B.map (Y'.δ 1)).tgt)
    (hz.endpoints.2.1.trans (HoArrow.src_map _ _))
    (hz.endpoints.2.2.trans (HoArrow.tgt_map _ _))
  obtain ⟨w, -, -, rfl⟩ := exists_hoArrow_lift (hψ _) (harr _) z₂
    (x := (C.map (Y'.δ 1)).src) (y := (D.map (Y'.δ 1)).tgt)
    (hw.endpoints.2.1.trans (HoArrow.src_map _ _))
    (hw.endpoints.2.2.trans (HoArrow.tgt_map _ _))
  rw [← HoArrow.map_id_arrow] at hA hB hC hD hz' hw'
  rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hT
  rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hT'
  have comp : ∀ (a : SimplexCategoryᵒᵖ) {u v w : HoArrow (Y'.obj a)},
      HoArrow.IsComposite (u.map (ψ.app a)) (v.map (ψ.app a)) (w.map (ψ.app a)) →
      HoArrow.IsComposite u v w :=
    fun a => isComposite_of_map (hψ a) (k a) (htri a)
  exact ⟨A, B, C, D, T, T', Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz, comp _ hT, comp _ hT',
    inj _ hA, inj _ hB, inj _ hC, inj _ hD, comp _ hu, comp _ hv,
    ⟨z, comp _ hz, comp _ hz'⟩, ⟨w, comp _ hw, comp _ hw'⟩⟩

end CobordismLow.DimensionTwo.DualPart
