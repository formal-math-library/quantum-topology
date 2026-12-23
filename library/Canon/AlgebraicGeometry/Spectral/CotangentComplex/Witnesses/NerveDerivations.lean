import Canon.AlgebraicGeometry.Spectral.CotangentComplex
import Canon.Lemmas.ComplementaryLemmas.CotangentComplex.ElementArrows
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Models.NervePushoutConverse

/-!
# Derivations of functors on ordinary categories

Let `α : G ⟶ G₀` be a transformation of functors `J ⥤ R`, such as the projections `A ⊕ N ⟶ A` of
the square-zero extensions of rings, and `F` a functor from `R` to sets.  The derivations of the
nerve of `F` along the nerve of `α` are the elements of the sets `F(A ⊕ N)`.  A derivation is
universal at its image in `F(A)` exactly when it has one map to every derivation with this image.

## Main definitions and results

* `ComplementaryLemmas.NerveDerivations.derivation`: the derivation of an element.
* `ComplementaryLemmas.NerveDerivations.isUniversalDerivation_iff`: the universal derivations.
* `ComplementaryLemmas.NerveDerivations.hasConnectiveCotangentComplex`: a criterion for a cotangent
  complex.
-/

noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Limits Opposite
open ComplementaryLemmas.CotangentComplex ComplementaryLemmas.ElementArrows InfinityCat SSet.ArrowVertex

namespace ComplementaryLemmas.NerveDerivations

section Fibre

variable {E B : Type 1} [Category.{0} E] [Category.{0} B] (P : E ⥤ B)

/-- The constant map sends every edge to an identity. -/
theorem const_app_one (b : B) {Z : SSet.{1}} (z : Z _⦋1⦌) :
    (const (nerveEquiv.symm b) : Z ⟶ nerve B).app _ z = ComposableArrows.mk₁ (𝟙 b) := by
  have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := Subsingleton.elim _ _
  exact (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (nerve B).map f.op (nerveEquiv.symm b)) h).trans
    (nerve.σ₀_mk₀_eq b)

/-- A morphism has the edge of an identity exactly when it is that identity. -/
theorem mk₁_eq_id_iff {b x y : B} (φ : x ⟶ y) (hx : x = b) (hy : y = b) :
    ComposableArrows.mk₁ φ = ComposableArrows.mk₁ (𝟙 b) ↔ φ = eqToHom (hx.trans hy.symm) := by
  subst hx hy
  rw [mk₁_eq_mk₁_iff]
  simp

/-- The point has one simplex in each dimension. -/
theorem point_ext {n : ℕ} (s t : (Δ[0] : SSet.{1}) _⦋n⦌) : s = t :=
  yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {P} {b : B}

/-- The object of `E` of a vertex of the fibre. -/
abbrev fibreObj (c : (fiber (nerveMap P) (nerveEquiv.symm b)) _⦋0⦌) : E :=
  nerveEquiv ((pullback.fst _ _ : fiber (nerveMap P) (nerveEquiv.symm b) ⟶ _).app _ c)

/-- The object of a vertex of the fibre lies over `b`. -/
theorem map_fibreObj (c : (fiber (nerveMap P) (nerveEquiv.symm b)) _⦋0⦌) :
    P.obj (fibreObj c) = b := by
  have h := congrArg (fun f => f.app _ c) (pullback.condition (f := nerveMap P)
    (g := (const (nerveEquiv.symm b) : Δ[0] ⟶ _)))
  simp only [NatTrans.comp_app_apply] at h
  exact congrArg nerveEquiv h

/-- An edge of the fibre is a morphism over the identity. -/
theorem exists_fibreHom {c w : (fiber (nerveMap P) (nerveEquiv.symm b)) _⦋0⦌} (e : Edge c w) :
    ∃ φ : fibreObj c ⟶ fibreObj w,
      P.map φ = eqToHom ((map_fibreObj c).trans (map_fibreObj w).symm) ∧
      (pullback.fst _ _ : fiber (nerveMap P) (nerveEquiv.symm b) ⟶ _).app _ e.edge =
        ComposableArrows.mk₁ φ := by
  have he : (pullback.fst _ _ : fiber (nerveMap P) (nerveEquiv.symm b) ⟶ _).app _ e.edge =
      ComposableArrows.mk₁ (nerve.homEquiv (e.map (pullback.fst _ _))) :=
    ((nerve.mk₁_homEquiv_apply (e.map (pullback.fst _ _))).trans
      (ComposableArrows.mk₁_hom (e.map (pullback.fst _ _)).edge)).symm
  refine ⟨_, ?_, he⟩
  rw [← mk₁_eq_id_iff _ (map_fibreObj c) (map_fibreObj w), ← nerveMap_app_mk₁, ← he,
    ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply, const_app_one]

/-- A morphism over the identity is an edge of the fibre. -/
theorem exists_edge {c w : (fiber (nerveMap P) (nerveEquiv.symm b)) _⦋0⦌}
    (φ : fibreObj c ⟶ fibreObj w)
    (hφ : P.map φ = eqToHom ((map_fibreObj c).trans (map_fibreObj w).symm)) :
    ∃ e : Edge c w, (pullback.fst _ _ : fiber (nerveMap P) (nerveEquiv.symm b) ⟶ _).app _ e.edge =
      ComposableArrows.mk₁ φ := by
  have h : (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      (const (nerveEquiv.symm b) : Δ[0] ⟶ _).app _
        (yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[1])) :=
    (nerveMap_app_mk₁ _ _).trans (((mk₁_eq_id_iff _ (map_fibreObj c)
      (map_fibreObj w)).2 hφ).trans (const_app_one b _).symm)
  refine ⟨Edge.mk (pullbackSimplex _ _ h) (pullback_ext ?_ (point_ext _ _))
    (pullback_ext ?_ (point_ext _ _)), fst_pullbackSimplex _ _ h⟩
  · refine (δ_naturality_apply _ _ _).trans ((congrArg _ (fst_pullbackSimplex _ _ h)).trans ?_)
    exact ComposableArrows.ext₀ rfl
  · refine (δ_naturality_apply _ _ _).trans ((congrArg _ (fst_pullbackSimplex _ _ h)).trans ?_)
    exact ComposableArrows.ext₀ rfl

variable (P)

/-- The object `x` is initial in its fibre. -/
def IsFibreInitial (x : E) : Prop :=
  ∀ (y : E) (h : P.obj x = P.obj y), ∃! φ : x ⟶ y, P.map φ = eqToHom h

variable {P}

/-- Vertices of the fibre. -/
theorem isHomInitial_fiber {c : (fiber (nerveMap P) (nerveEquiv.symm b)) _⦋0⦌}
    (hc : IsFibreInitial P (fibreObj c)) : IsHomInitial _ c := by
  refine NervePushout.isHomInitial_of_esep (NervePushout.esep_pullback _ _
    (fun _ _ _ h => hom_ext_of_app_one h) NervePushout.esep_point) c (fun w e e' => ?_) fun w => ?_
  · obtain ⟨φ, hφ, h⟩ := exists_fibreHom e
    obtain ⟨φ', hφ', h'⟩ := exists_fibreHom e'
    obtain rfl : φ = φ' := (hc _ _).unique hφ hφ'
    exact Edge.ext (pullback_ext (h.trans h'.symm) (point_ext _ _))
  · obtain ⟨φ, hφ, -⟩ := hc _ ((map_fibreObj c).trans (map_fibreObj w).symm)
    exact (exists_edge φ hφ).nonempty

/-- Every object over `b` is a vertex of the fibre. -/
theorem exists_fibreObj (y : E) (hy : P.obj y = b) :
    ∃ w : (fiber (nerveMap P) (nerveEquiv.symm b)) _⦋0⦌, fibreObj w = y := by
  subst hy
  have h := (nerveMap_app_zero P y).trans (NervePushout.const_app_zero' (T := nerve B)
    (nerveEquiv.symm (P.obj y)) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})))).symm
  exact ⟨pullbackSimplex _ _ h, (congrArg nerveEquiv (fst_pullbackSimplex _ _ h)).trans
    (nerveEquiv.apply_symm_apply y)⟩

/-- Edges out of an initial vertex with the same target have the same image in a nerve. -/
theorem app_edge_eq {Q : SSet.{1}} {c w : Q _⦋0⦌} (hc : IsHomInitial Q c) (q : Q ⟶ nerve E)
    (e₀ e₁ : Edge c w) : q.app _ e₀.edge = q.app _ e₁.edge := by
  obtain ⟨d, ⟨cA⟩, ⟨cB⟩⟩ := exists_compStruct_of_isHomInitial hc e₀ e₁
  have hA := nerve.homEquiv_comp (cA.map q)
  have hB := nerve.homEquiv_comp (cB.map q)
  rw [Edge.map_id] at hA hB
  have hA' : nerve.homEquiv (e₁.map q) = nerve.homEquiv (d.map q) :=
    ((Category.id_comp _).symm.trans
      (congrArg (· ≫ nerve.homEquiv (e₁.map q)) (nerve.homEquiv_id _).symm)).trans hA
  have hB' : nerve.homEquiv (e₀.map q) = nerve.homEquiv (d.map q) :=
    ((Category.comp_id _).symm.trans
      (congrArg (nerve.homEquiv (e₀.map q) ≫ ·) (nerve.homEquiv_id _).symm)).trans hB
  exact congrArg Edge.edge (nerve.homEquiv.injective (hB'.trans hA'.symm))

/-- The initial vertices of the fibre are the objects that are initial over `b`. -/
theorem isHomInitial_fiber_iff {c : (fiber (nerveMap P) (nerveEquiv.symm b)) _⦋0⦌} :
    IsHomInitial _ c ↔ IsFibreInitial P (fibreObj c) := by
  refine ⟨fun hc y hy => ?_, isHomInitial_fiber⟩
  obtain ⟨w, rfl⟩ := exists_fibreObj (b := b) y (hy.symm.trans (map_fibreObj c))
  obtain ⟨e⟩ := nonempty_edge_of_isHomInitial hc w
  obtain ⟨φ, hφ, he⟩ := exists_fibreHom e
  refine ⟨φ, hφ, fun φ' hφ' => ?_⟩
  obtain ⟨e', he'⟩ := exists_edge φ' hφ'
  obtain ⟨_, _, h⟩ := (mk₁_eq_mk₁_iff _ _).1
    (he'.symm.trans ((app_edge_eq hc (pullback.fst _ _) e' e).trans he))
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- A coCartesian edge of a nerve is a coCartesian morphism. -/
theorem existsUnique_of_isCocartesianEdge {x y : E} {f : x ⟶ y}
    (hf : IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f)) ⦃z : E⦄ (g : x ⟶ z)
    (w : P.obj y ⟶ P.obj z) (hw : P.map f ≫ w = P.map g) :
    ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g := by
  have ha {a b : E} (φ : a ⟶ b) : arrowBelow (nerveMap P) (nerve.edgeMk φ) = P.map φ := by
    have h := (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply
      ((nerve.edgeMk φ).map (nerveMap P)))).trans (nerveMap_app_mk₁ P φ)
    obtain ⟨_, _, h⟩ := (mk₁_eq_mk₁_iff _ _).1 h
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  have he : IsCoCartesianEdge (nerveMap P) (nerve.edgeMk f).edge := fun n σ₀ τ hτ hσ₀ => by
    obtain ⟨⟨l⟩⟩ := hf n σ₀ τ hσ₀ ⟨hτ⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  obtain ⟨r, hr, ⟨s⟩⟩ := he.exists_comp_eq (nerve.edgeMk g) w ((congrArg (· ≫ w) (ha f)).trans
    (hw.trans (ha g).symm))
  obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective r
  refine ⟨χ, ⟨(ha χ).symm.trans hr, (nerve.nonempty_compStruct_iff f χ g).1 ⟨s⟩⟩, fun χ' hχ' => ?_⟩
  obtain ⟨s'⟩ := (nerve.nonempty_compStruct_iff f χ' g).2 hχ'.2
  have h := he.eq_of_comp_eq (((ha χ').trans hχ'.1).trans hr.symm)
    ((Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).symm)
  have hi {a b : E} (φ : a ⟶ b) : arrowBelow (𝟙 (nerve E)) (nerve.edgeMk φ) = φ :=
    (congrArg nerve.homEquiv (Edge.ext rfl :
      (nerve.edgeMk φ).map (𝟙 (nerve E)) = nerve.edgeMk φ)).trans (nerve.homEquiv_edgeMk _)
  exact (hi χ').symm.trans (((indexFunctor_map _ (nerve.edgeMk χ')).symm.trans
    ((congrArg (indexFunctor (𝟙 (nerve E))).map h).trans
      (indexFunctor_map _ (nerve.edgeMk χ)))).trans (hi χ))

/-- An isomorphism of simplicial sets carries coCartesian edges to coCartesian edges. -/
theorem isCocartesianEdge_of_app {X Y S : SSet.{1}} (θ : X ⟶ Y) [IsIso θ] {q : Y ⟶ S} {e : X _⦋1⦌}
    (he : IsCocartesianEdge q (θ.app _ e)) : IsCocartesianEdge (θ ≫ q) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ θ) τ (congrArg (θ.app _) hσ) ⟨by rw [Category.assoc, sq.w]⟩
  exact ⟨⟨⟨l.l ≫ inv θ, by rw [← Category.assoc, l.fac_left, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id], by rw [Category.assoc, IsIso.inv_hom_id_assoc, l.fac_right]⟩⟩⟩

end Fibre

variable {J R : Type 1} [Category.{0} J] [Category.{0} R] {G G₀ : J ⥤ R} (α : G ⟶ G₀)
  (F : R ⥤ Type)

/-- An element of `F(A ⊕ N)` goes to its image in `F(A)`. -/
theorem ofElements_point : (ofElements α F : _ ⟶ derivations _ _) ≫ derivations.point _ _ =
    nerveMap (toArrow α F ⋙ Arrow.rightFunc) :=
  ofElements_target α F

/-- The functor that sends an element of `F(A ⊕ N)` to its image in `F(A)`. -/
abbrev image : (G ⋙ F).Elements ⥤ F.Elements :=
  toArrow α F ⋙ Arrow.rightFunc

/-- The fibre of derivations at a point. -/
def fiberIso (y : F.Elements) : fiber (nerveMap (image α F)) (nerveEquiv.symm y) ≅
    fiber (derivations.point (transformationArrow α) (nerveMap (CategoryOfElements.π F)))
      (nerveEquiv.symm y) :=
  asIso (pullback.map _ _ _ _ (ofElements α F) (𝟙 _) (𝟙 _)
    (by rw [ofElements_point, Category.comp_id]) (by rw [Category.comp_id, Category.id_comp]))

/-- The derivation of an element of `F(A ⊕ N)`. -/
abbrev derivation (x : (G ⋙ F).Elements) :
    (derivations (transformationArrow α) (nerveMap (CategoryOfElements.π F))) _⦋0⦌ :=
  (ofElements α F).app (op ⦋0⦌) (nerveEquiv.symm x)

variable {α F}

/-- The point of a derivation is the image of the element. -/
theorem point_derivation (x : (G ⋙ F).Elements) : (derivations.point _ _).app (op ⦋0⦌)
    (derivation α F x) = (nerveEquiv.symm ((image α F).obj x) : nerve F.Elements _⦋0⦌) :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans ((congrArg (fun f => f.app (op ⦋0⦌)
    (nerveEquiv.symm x)) (ofElements_point α F)).trans (nerveMap_app_zero _ x))

/-- Universal derivations at a given point. -/
theorem isUniversalDerivation_iff_exists {C T Z : SSet.{1}} {τ : T ⟶ (ihom Δ[1]).obj C} {p : Z ⟶ C}
    {d : (derivations τ p) _⦋0⦌} {η : Z _⦋0⦌} (h : (derivations.point τ p).app _ d = η) :
    IsUniversalDerivation τ p d ↔ ∃ v : (fiber (derivations.point τ p) η) _⦋0⦌,
      (pullback.fst _ _ : fiber (derivations.point τ p) η ⟶ _).app _ v = d ∧ IsHomInitial _ v := by
  subst h
  rfl

/-- Universal derivations are initial among the derivations with the same image. -/
theorem isUniversalDerivation_iff {x : (G ⋙ F).Elements} :
    IsUniversalDerivation (transformationArrow α) (nerveMap (CategoryOfElements.π F))
      (derivation α F x) ↔ IsFibreInitial (image α F) x := by
  rw [isUniversalDerivation_iff_exists (point_derivation x)]
  have hf (v) : (pullback.fst _ _ : fiber (derivations.point (transformationArrow α)
      (nerveMap (CategoryOfElements.π F))) _ ⟶ _).app _
        ((fiberIso α F ((image α F).obj x)).hom.app _ v) = derivation α F (fibreObj v) := by
    have h := congrArg (fun f => f.app (op ⦋0⦌) v) (pullback.lift_fst (f := derivations.point _ _)
      (pullback.fst (nerveMap (image α F)) (const (nerveEquiv.symm ((image α F).obj x))) ≫
        ofElements α F) (pullback.snd _ _ ≫ 𝟙 _) (by
          rw [Category.assoc, ofElements_point, pullback.condition, Category.comp_id]))
    exact h.trans (congrArg ((ofElements α F).app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _).symm)
  constructor
  · rintro ⟨v, hv, hi⟩
    obtain ⟨v, rfl⟩ : ∃ w, (fiberIso α F ((image α F).obj x)).hom.app _ w = v :=
      ⟨(fiberIso α F ((image α F).obj x)).inv.app _ v, by
        rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]; rfl⟩
    have h : fibreObj v = x := nerveEquiv.symm.injective (((isIso_iff_bijective _).1
      (inferInstance : IsIso ((ofElements α F).app (op ⦋0⦌)))).1 ((hf v).symm.trans hv))
    exact h ▸ isHomInitial_fiber_iff.1 ((isHomInitial_iff_of_iso _ _).1 hi)
  · intro hx
    obtain ⟨v, hv⟩ := exists_fibreObj (P := image α F) (b := (image α F).obj x) x rfl
    exact ⟨_, (hf v).trans (congrArg _ hv), (isHomInitial_iff_of_iso _ _).2
      (isHomInitial_fiber_iff.2 (hv.symm ▸ hx))⟩

/-- A functor has a connective cotangent complex if over every element `η ∈ F(A)` there is a
derivation with exactly one map over every `A ⟶ B` to every derivation over `B`. -/
theorem hasConnectiveCotangentComplex (h : ∀ η : F.Elements, ∃ x : (G ⋙ F).Elements,
    (image α F).obj x = η ∧ ∀ (y) (g : (image α F).obj x ⟶ (image α F).obj y),
      ∃! φ : x ⟶ y, (image α F).map φ = g) :
    HasConnectiveCotangentComplex (transformationArrow α) (nerveMap (CategoryOfElements.π F)) := by
  refine ⟨fun η => ?_, fun e he hs => ?_⟩
  · obtain ⟨η, rfl⟩ := nerveEquiv.symm.surjective η
    obtain ⟨x, rfl, hx⟩ := h η
    exact ⟨derivation α F x, point_derivation x, isUniversalDerivation_iff.2 fun y hy => hx y _⟩
  · obtain ⟨s, rfl⟩ := ((isIso_iff_bijective _).1 (inferInstance :
      IsIso ((ofElements α F).app (op ⦋1⦌)))).2 e
    obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective s
    have he' := isCocartesianEdge_of_app (ofElements α F) he
    rw [ofElements_point] at he'
    have h₁ : (derivations _ _).δ 1 ((ofElements α F).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
        derivation α F x :=
      (δ_naturality_apply (ofElements α F) 1 _).symm.trans
        (congrArg ((ofElements α F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    have h₀ : (derivations _ _).δ 0 ((ofElements α F).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
        derivation α F y :=
      (δ_naturality_apply (ofElements α F) 0 _).symm.trans
        (congrArg ((ofElements α F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    rw [h₀, isUniversalDerivation_iff]
    rw [h₁, isUniversalDerivation_iff] at hs
    obtain ⟨x₀, hx₀, hu⟩ := h ((image α F).obj x)
    obtain ⟨χ, hχ, -⟩ := hu x (eqToHom hx₀)
    obtain ⟨ψ, hψ, -⟩ := hs x₀ hx₀.symm
    have hψχ : ψ ≫ χ = 𝟙 x := (hs x rfl).unique
      (by rw [Functor.map_comp, hψ, hχ, eqToHom_trans]) ((image α F).map_id x)
    have hx {z} (g : (image α F).obj x ⟶ (image α F).obj z) :
        ∃! ζ : x ⟶ z, (image α F).map ζ = g := by
      obtain ⟨ζ, hζ, -⟩ := hu z (eqToHom hx₀ ≫ g)
      refine ⟨ψ ≫ ζ, ?_, fun ζ' hζ' => ?_⟩
      · change (image α F).map (ψ ≫ ζ) = g
        rw [Functor.map_comp, hψ, hζ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · have h : χ ≫ ζ' = χ ≫ ψ ≫ ζ := (hu z (eqToHom hx₀ ≫ g)).unique
          (by rw [Functor.map_comp, hχ]; exact congrArg _ hζ') (by
            rw [Functor.map_comp, Functor.map_comp, hχ, hψ, hζ, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp])
        rw [← Category.id_comp ζ', ← hψχ, Category.assoc, h, reassoc_of% hψχ]
    intro z hz
    obtain ⟨ζ, hζ, hζu⟩ := hx ((image α F).map φ ≫ eqToHom hz)
    obtain ⟨k, hk, hku⟩ := existsUnique_of_isCocartesianEdge he' ζ (eqToHom hz) hζ.symm
    exact ⟨k, hk.1, fun k' hk' => hku k' ⟨hk', hζu _ (((image α F).map_comp φ k').trans
      (congrArg (_ ≫ ·) hk'))⟩⟩

end ComplementaryLemmas.NerveDerivations

end
