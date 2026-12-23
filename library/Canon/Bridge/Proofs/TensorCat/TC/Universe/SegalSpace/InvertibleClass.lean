import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.SegalSpace.ImageEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Invertible edges and the homotopy category

Edges in one component of the space of morphisms have isomorphic classes in the homotopy category,
so an edge is invertible exactly when its class is an isomorphism.

A prime marks the version in every universe of a notion of universe `0`.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace Canon

namespace SimplicialSpace

open PathGroupoid VertexFibreSimplex'

variable {X : SimplicialSpace.{w}} (hX : X.IsSegalSpace)

namespace HomotopyCategory'

/-- A class whose simplex is degenerate is an isomorphism, whatever its paths. -/
theorem isIso_of_degenerate {a b : HomotopyCategory' X hX}
    (s : (X.vertexFibre' (a := ⦋1⦌) ![a.pt, b.pt]) _⦋0⦌) (w : (X _⦋0⦌) _⦋0⦌)
    (hs : s.simplex = (X.σ 0).app _ w) : IsIso (show a ⟶ b from SSet.π₀.mk s) := by
  have := hX.isKan
  have key : ∀ (x y : (X _⦋0⦌) _⦋0⦌) (p q : (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ X _⦋0⦌)
      (hp : SSet.ι₀ ≫ p = SSet.const x) (hp' : SSet.ι₁ ≫ p = SSet.yonedaEquiv.symm w)
      (hq : SSet.ι₀ ≫ q = SSet.const y) (hq' : SSet.ι₁ ≫ q = SSet.yonedaEquiv.symm w)
      (c : (X.vertexFibre' (a := ⦋1⦌) ![x, y]) _⦋0⦌) (d : (X.vertexFibre' (a := ⦋1⦌) ![y, x]) _⦋0⦌),
      c.simplex = (X.σ 0).app _ w → c.path = ![p, q] →
      d.simplex = (X.σ 0).app _ w → d.path = ![q, p] →
      HomClass'.comp hX (SSet.π₀.mk c) (SSet.π₀.mk d) = HomClass'.id x := by
    intro x y p q hp hp' hq hq' c d hc hcp hd hdp
    have hv : ∀ i : Fin 3, (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op ⦋0⦌)
        ((X.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app _ w) = w := fun i ↦ by
      rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
        Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋2⦌ i ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (𝟙 _),
        op_id, X.map_id]
      rfl
    let u : (X.vertexFibre' (a := ⦋2⦌) ![x, y, x]) _⦋0⦌ :=
      { simplex := (X.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app _ w
        path := ![p, q, p]
        path_zero := fun i ↦ by fin_cases i <;> assumption
        path_one := fun i ↦ by rw [hv i]; fin_cases i <;> assumption }
    have hdeg : ∀ θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌, (X.map θ.op).app _ u.simplex =
        (X.σ 0).app _ w := fun θ ↦ by
      rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
        Subsingleton.elim (θ ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
      rfl
    have k₂ : ∀ i, ![x, y] i = ![x, y, x] ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) :=
      Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    have k₀ : ∀ i, ![y, x] i = ![x, y, x] ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) :=
      Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    have k₁ : ∀ i, ![x, x] i = ![x, y, x] ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) :=
      Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    have e₂ : c = (vertexFibre'.reindex _ k₂).app _ u :=
      VertexFibreSimplex'.ext (hc.trans (hdeg _).symm)
        (hcp.trans (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
    have e₀ : d = (vertexFibre'.reindex _ k₀).app _ u :=
      VertexFibreSimplex'.ext (hd.trans (hdeg _).symm)
        (hdp.trans (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
    rw [e₂, e₀]
    refine (HomClass'.comp_triangle hX (SSet.π₀.mk u) (𝟙 ⦋2⦌) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) k₂ k₀ k₁).trans ?_
    let v : (X.vertexFibre' (a := ⦋0⦌) ![x]) _⦋0⦌ :=
      { simplex := w
        path := ![p]
        path_zero := fun i ↦ by fin_cases i; exact hp
        path_one := fun i ↦ by
          obtain rfl : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 i.isLt)
          refine hp'.trans (congrArg _ ?_)
          rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _), op_id, X.map_id]
          rfl }
    have h₀ : ∀ i, ![x, x] i = ![x] ((SimplexCategory.σ (0 : Fin 1)).toOrderHom i) :=
      Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    have e₁ : (vertexFibre'.reindex _ k₁).app (op ⦋0⦌) u =
        (vertexFibre'.reindex (SimplexCategory.σ (0 : Fin 1)) h₀).app _ v :=
      VertexFibreSimplex'.ext (hdeg _) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    refine (congrArg SSet.π₀.mk e₁).trans ?_
    exact congrArg (SSet.mapπ₀ (vertexFibre'.reindex (SimplexCategory.σ (0 : Fin 1)) h₀))
      ((vertexFibre'.subsingleton_π₀ ![x]).elim (SSet.π₀.mk v) _)
  have hw : ∀ i : Fin 2, SSet.ι₁ ≫ s.path i = SSet.yonedaEquiv.symm w := fun i ↦ by
    rw [s.path_one i, hs, SimplicialObject.σ_def, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0) (𝟙 _),
      op_id, X.map_id]
    rfl
  let t : (X.vertexFibre' (a := ⦋1⦌) ![b.pt, a.pt]) _⦋0⦌ :=
    { simplex := s.simplex
      path := ![s.path 1, s.path 0]
      path_zero := Fin.forall_fin_two.2 ⟨s.path_zero 1, s.path_zero 0⟩
      path_one := fun i ↦ by
        have := s.path_one i
        rw [← this, hw i]
        fin_cases i
        exacts [hw 1, hw 0] }
  refine ⟨SSet.π₀.mk t, ?_, ?_⟩
  · exact key a.pt b.pt _ _ (s.path_zero 0) (hw 0) (s.path_zero 1) (hw 1) s t hs
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) hs rfl
  · exact key b.pt a.pt _ _ (s.path_zero 1) (hw 1) (s.path_zero 0) (hw 0) t s hs rfl hs
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The class of an edge, between its own ends. -/
noncomputable abbrev edgeClass (σ : (X _⦋1⦌) _⦋0⦌) :=
  imageEdge hX (𝟙 X) σ

/-- A class is conjugate to the class of its simplex. -/
theorem exists_conj {a b : HomotopyCategory' X hX}
    (c : (X.vertexFibre' (a := ⦋1⦌) ![a.pt, b.pt]) _⦋0⦌) :
    ∃ (p : a ⟶ ⟨(X.vertexMap' ⦋1⦌ 0).app _ c.simplex⟩)
      (q : (⟨(X.vertexMap' ⦋1⦌ 1).app _ c.simplex⟩ : HomotopyCategory' X hX) ⟶ b),
      IsIso p ∧ IsIso q ∧ (show a ⟶ b from SSet.π₀.mk c) = p ≫ edgeClass hX c.simplex ≫ q := by
  let τ := c.simplex
  let w₀ := (X.vertexMap' ⦋1⦌ 0).app (op ⦋0⦌) τ
  let w₁ := (X.vertexMap' ⦋1⦌ 1).app (op ⦋0⦌) τ
  let k : ∀ w : (X _⦋0⦌) _⦋0⦌, (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ X _⦋0⦌ :=
    fun w ↦ fst _ _ ≫ SSet.const w
  have k₁ : ∀ w, SSet.ι₁ ≫ k w = SSet.yonedaEquiv.symm w := fun w ↦ by
    simp only [k, SSet.ι₁_fst_assoc]
    exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
  have k₀ : ∀ w, SSet.ι₀ ≫ k w = SSet.const w := fun w ↦ by simp [k]
  have hv : ∀ (j : Fin 2) (i : Fin 3), (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op ⦋0⦌)
      ((X.σ j).app _ τ) = (X.vertexMap' ⦋1⦌ (Fin.predAbove j i)).app _ τ := fun j i ↦ by
    rw [SimplicialObject.σ_def, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
    congr 1
  have hp : ∀ i : Fin 2, SSet.ι₁ ≫ c.path i =
      SSet.yonedaEquiv.symm ((X.vertexMap' ⦋1⦌ i).app _ τ) := c.path_one
  let u : (X.vertexFibre' (a := ⦋2⦌) ![a.pt, w₀, b.pt]) _⦋0⦌ :=
    { simplex := (X.σ 0).app _ τ
      path := ![c.path 0, k w₀, c.path 1]
      path_zero := fun i ↦ by
        fin_cases i
        exacts [c.path_zero 0, k₀ w₀, c.path_zero 1]
      path_one := fun i ↦ by
        rw [hv]
        fin_cases i
        exacts [hp 0, k₁ w₀, hp 1] }
  let u' : (X.vertexFibre' (a := ⦋2⦌) ![w₀, w₁, b.pt]) _⦋0⦌ :=
    { simplex := (X.σ 1).app _ τ
      path := ![k w₀, k w₁, c.path 1]
      path_zero := fun i ↦ by
        fin_cases i
        exacts [k₀ w₀, k₀ w₁, c.path_zero 1]
      path_one := fun i ↦ by
        rw [hv]
        fin_cases i
        exacts [k₁ w₀, k₁ w₁, hp 1] }
  have r : ∀ (j : Fin 2) (i : Fin 3) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌),
      SimplexCategory.δ i ≫ SimplexCategory.σ j = θ →
      (X.map (SimplexCategory.δ i).op).app (op ⦋0⦌) ((X.σ j).app _ τ) =
        (X.map θ.op).app _ τ := fun j i θ h ↦ by
    rw [SimplicialObject.σ_def, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, h]
  have d₁ : ∀ i, ![a.pt, b.pt] i = ![a.pt, w₀, b.pt]
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have d₂ : ∀ i, ![a.pt, w₀] i = ![a.pt, w₀, b.pt]
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have d₀ : ∀ i, ![w₀, b.pt] i = ![a.pt, w₀, b.pt]
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have d₁' : ∀ i, ![w₀, b.pt] i = ![w₀, w₁, b.pt]
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have d₂' : ∀ i, ![w₀, w₁] i = ![w₀, w₁, b.pt]
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have d₀' : ∀ i, ![w₁, b.pt] i = ![w₀, w₁, b.pt]
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  let P := (vertexFibre'.reindex _ d₂).app (op ⦋0⦌) u
  let Q := (vertexFibre'.reindex _ d₀').app (op ⦋0⦌) u'
  let a' : HomotopyCategory' X hX := ⟨w₀⟩
  let b' : HomotopyCategory' X hX := ⟨w₁⟩
  refine ⟨(show a ⟶ a' from SSet.π₀.mk P), (show b' ⟶ b from SSet.π₀.mk Q),
    isIso_of_degenerate hX P w₀ ?_, isIso_of_degenerate hX Q w₁ ?_, ?_⟩
  · refine (r 0 2 (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (by ext i; fin_cases i <;> rfl)).trans ?_
    rw [op_comp, Functor.map_comp]
    rfl
  · refine (r 1 0 (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (by ext i; fin_cases i <;> rfl)).trans ?_
    rw [op_comp, Functor.map_comp]
    rfl
  have hid : ∀ σ : (X _⦋1⦌) _⦋0⦌, (X.map (𝟙 ⦋1⦌ : (⦋1⦌ : SimplexCategory) ⟶ _).op).app _ σ = σ :=
    fun σ ↦ by rw [op_id, X.map_id]; rfl
  have step₁ := HomClass'.comp_triangle hX (SSet.π₀.mk u) (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) d₂ d₀ d₁
  have step₂ := HomClass'.comp_triangle hX (SSet.π₀.mk u') (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) d₂' d₀' d₁'
  have e : (vertexFibre'.reindex _ d₁).app (op ⦋0⦌) u = c :=
    VertexFibreSimplex'.ext
      ((r 0 1 (𝟙 _) (by ext i; fin_cases i <;> rfl)).trans (hid τ))
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have e' : (vertexFibre'.reindex _ d₁').app (op ⦋0⦌) u' =
      (vertexFibre'.reindex _ d₀).app (op ⦋0⦌) u :=
    VertexFibreSimplex'.ext
      (((r 1 1 (𝟙 _) (by ext i; fin_cases i <;> rfl)).trans (hid τ)).trans
        ((r 0 0 (𝟙 _) (by ext i; fin_cases i <;> rfl)).trans (hid τ)).symm)
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have e'' : SSet.π₀.mk ((vertexFibre'.reindex _ d₂').app (op ⦋0⦌) u') = edgeClass hX τ :=
    congrArg SSet.π₀.mk (VertexFibreSimplex'.ext
      ((r 1 2 (𝟙 _) (by ext i; fin_cases i <;> rfl)).trans (hid τ))
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  refine ((congrArg SSet.π₀.mk e).symm.trans step₁.symm).trans ?_
  refine congrArg (HomClass'.comp hX (SSet.π₀.mk P)) ?_
  refine ((congrArg SSet.π₀.mk e').symm.trans step₂.symm).trans ?_
  exact congrArg (HomClass'.comp hX · (SSet.π₀.mk Q)) e''

/-- Edges in one component have conjugate classes. -/
theorem exists_iso_of_π₀_eq {σ τ : (X _⦋1⦌) _⦋0⦌} (h : SSet.π₀.mk σ = SSet.π₀.mk τ) :
    Nonempty (Arrow.mk (edgeClass hX σ) ≅ Arrow.mk (edgeClass hX τ)) := by
  have := hX.isKan
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq h
  let c : (X.vertexFibre' (a := ⦋1⦌)
      ![(X.vertexMap' ⦋1⦌ 0).app _ σ, (X.vertexMap' ⦋1⦌ 1).app _ σ]) _⦋0⦌ :=
    { simplex := τ
      path := fun i ↦ edgePath' (E.map (X.vertexMap' ⦋1⦌ i))
      path_zero := Fin.forall_fin_two.2 ⟨edgePath_zero' _, edgePath_zero' _⟩
      path_one := fun i ↦ edgePath_one' _ }
  have hc : edgeClass hX σ = SSet.π₀.mk c := by
    refine π₀_mk_eq_of_related' ⟨E, fun i ↦ ?_⟩
    refine triangle_congr' (a := SSet.Edge.id ((X.vertexMap' ⦋1⦌ i).app _ σ))
      (b := E.map (X.vertexMap' ⦋1⦌ i)) (c := E.map (X.vertexMap' ⦋1⦌ i))
      (by rw [cls_id, Category.id_comp]) ?_ rfl (pathEdge_edgePath' _ _ _).symm
    refine (homotopyEdge_fst' _).symm.trans ?_
    rw [yonedaEquiv_symm_vertex']
    fin_cases i <;> rfl
  obtain ⟨p, q, hp, hq, e⟩ := exists_conj hX (a := ⟨_⟩) (b := ⟨_⟩) c
  refine ⟨Arrow.isoMk (@asIso _ _ _ _ p hp) (@asIso _ _ _ _ q hq).symm ?_⟩
  show p ≫ edgeClass hX τ = edgeClass hX σ ≫ @inv _ _ _ _ q hq
  exact (@IsIso.eq_comp_inv _ _ _ _ _ q hq _ _).2
      (((Category.assoc _ _ _).trans e.symm).trans hc.symm)

/-- The class of a degenerate edge is an isomorphism. -/
theorem isIso_edgeClass_σ (z : (X _⦋0⦌) _⦋0⦌) : IsIso (edgeClass hX ((X.σ 0).app _ z)) :=
  isIso_of_degenerate hX _ z rfl

/-- The short edges of a triangle compose to its long edge, up to identifications of ends. -/
theorem edgeClass_triangle (s : (X _⦋2⦌) _⦋0⦌) :
    ∃ (a b c : HomotopyCategory' X hX) (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c),
      f ≫ g = h ∧ Nonempty (Arrow.mk f ≅ Arrow.mk (edgeClass hX ((X.δ 2).app _ s))) ∧
      Nonempty (Arrow.mk g ≅ Arrow.mk (edgeClass hX ((X.δ 0).app _ s))) ∧
      Nonempty (Arrow.mk h ≅ Arrow.mk (edgeClass hX ((X.δ 1).app _ s))) := by
  let v : Fin 3 → (X _⦋0⦌) _⦋0⦌ :=
    fun i ↦ (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app _ s
  let u : (X.vertexFibre' (a := ⦋2⦌) v) _⦋0⦌ := vertexFibre'.ofSimplex s fun _ ↦ rfl
  have k₂ : ∀ i, ![v 0, v 1] i = v ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have k₀ : ∀ i, ![v 1, v 2] i = v ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have k₁ : ∀ i, ![v 0, v 2] i = v ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have conj : ∀ (a b : HomotopyCategory' X hX)
      (c : (X.vertexFibre' (a := ⦋1⦌) ![a.pt, b.pt]) _⦋0⦌) (σ : (X _⦋1⦌) _⦋0⦌),
      c.simplex = σ → Nonempty (Arrow.mk (show a ⟶ b from SSet.π₀.mk c) ≅ Arrow.mk
          (edgeClass hX σ)) := by
    rintro a b c _ rfl
    obtain ⟨p, q, hp, hq, e⟩ := exists_conj hX c
    refine ⟨Arrow.isoMk (@asIso _ _ _ _ p hp) (@asIso _ _ _ _ q hq).symm ?_⟩
    show p ≫ edgeClass hX c.simplex = (show a ⟶ b from SSet.π₀.mk c) ≫ inv q
    exact (@IsIso.eq_comp_inv _ _ _ _ _ q hq _ _).2 ((Category.assoc _ _ _).trans e.symm)
  exact ⟨⟨v 0⟩, ⟨v 1⟩, ⟨v 2⟩, SSet.π₀.mk ((vertexFibre'.reindex _ k₂).app _ u),
    SSet.π₀.mk ((vertexFibre'.reindex _ k₀).app _ u),
    SSet.π₀.mk ((vertexFibre'.reindex _ k₁).app _ u),
    HomClass'.comp_triangle hX (SSet.π₀.mk u) (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) k₂ k₀ k₁, conj ⟨v 0⟩ ⟨v 1⟩ _ _ rfl, conj ⟨v 1⟩ ⟨v 2⟩ _ _ rfl,
    conj ⟨v 0⟩ ⟨v 2⟩ _ _ rfl⟩

/-- An edge is invertible exactly when its class is an isomorphism. -/
theorem isInvertibleEdge_iff_isIso (f : (X _⦋1⦌) _⦋0⦌) :
    X.IsInvertibleEdge f ↔ IsIso (edgeClass hX f) := by
  have := hX.isKan
  have iso : ∀ {f g : Arrow (HomotopyCategory' X hX)}, (f ≅ g) → IsIso g.hom → IsIso f.hom :=
    fun {f g} e _ ↦ by rw [← Arrow.inv_left_hom_right e.symm.hom]; infer_instance
  constructor
  · rintro ⟨⟨s, z, hs, hz⟩, t, z', ht, hz'⟩
    obtain ⟨a, b, c, p, q, h, hpq, ⟨ep⟩, -, ⟨eh⟩⟩ := edgeClass_triangle hX s
    obtain ⟨a', b', c', p', q', h', hpq', -, ⟨eq'⟩, ⟨eh'⟩⟩ := edgeClass_triangle hX t
    obtain ⟨ef⟩ := exists_iso_of_π₀_eq hX hs
    obtain ⟨ez⟩ := exists_iso_of_π₀_eq hX hz
    obtain ⟨ef'⟩ := exists_iso_of_π₀_eq hX ht
    obtain ⟨ez'⟩ := exists_iso_of_π₀_eq hX hz'
    have hh : IsIso h := iso (eh ≪≫ ez) (isIso_edgeClass_σ hX z)
    have hh' : IsIso h' := iso (eh' ≪≫ ez') (isIso_edgeClass_σ hX z')
    have e₁ := (ep ≪≫ ef).symm
    have e₂ := (eq' ≪≫ ef').symm
    have mono : IsSplitMono (edgeClass hX f) := by
      refine IsSplitMono.mk' ⟨e₁.hom.right ≫ q ≫ inv h ≫ e₁.inv.left, ?_⟩
      have w := Arrow.w e₁.hom
      simp only [Arrow.mk_hom] at w
      rw [← Category.assoc, ← w, Category.assoc, ← Category.assoc p, hpq, IsIso.hom_inv_id_assoc]
      rw [← Arrow.comp_left, Iso.hom_inv_id]; rfl
    have epi : IsSplitEpi (edgeClass hX f) := by
      refine IsSplitEpi.mk' ⟨e₂.hom.right ≫ inv h' ≫ p' ≫ e₂.inv.left, ?_⟩
      have w := Arrow.w e₂.inv
      simp only [Arrow.mk_hom] at w
      simp only [Category.assoc, w]
      rw [← Category.assoc p', hpq', IsIso.inv_hom_id_assoc, ← Arrow.comp_right,
          Iso.hom_inv_id]; rfl
    exact isIso_of_mono_of_isSplitEpi _
  · intro hf
    let x := (X.vertexMap' ⦋1⦌ 0).app (op ⦋0⦌) f
    let y := (X.vertexMap' ⦋1⦌ 1).app (op ⦋0⦌) f
    have side : ∀ (x y : (X _⦋0⦌) _⦋0⦌) (c : HomClass' x y) (d : HomClass' y x),
        HomClass'.comp hX c d = HomClass'.id x → ∃ (s : (X _⦋2⦌) _⦋0⦌)
          (p : (X.vertexFibre' (a := ⦋1⦌) ![x, y]) _⦋0⦌)
          (q : (X.vertexFibre' (a := ⦋1⦌) ![y, x]) _⦋0⦌),
          SSet.π₀.mk p = c ∧ SSet.π₀.mk q = d ∧
          SSet.π₀.mk ((X.δ 2).app _ s) = SSet.π₀.mk p.simplex ∧
          SSet.π₀.mk ((X.δ 0).app _ s) = SSet.π₀.mk q.simplex ∧
          SSet.π₀.mk ((X.δ 1).app _ s) = SSet.π₀.mk ((X.σ 0).app _ x) := by
      intro x y c d hcd
      obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective d
      obtain ⟨u, hu⟩ := (vertexFibre'.splitting_bijective (m := 1) (l := 1) (x := ![x, y, x])
        (xf := ![x, y]) (xb := ![y, x]) hX (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).2 (SSet.π₀.mk p, SSet.π₀.mk q)
      obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective u
      obtain ⟨hp, hq⟩ := Prod.mk.inj hu
      obtain ⟨e₂, -⟩ := π₀_mk_eq_iff_related'.1 hp
      obtain ⟨e₀, -⟩ := π₀_mk_eq_iff_related'.1 hq
      have k₁ : ∀ i, ![x, x] i = ![x, y, x] ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) :=
        Fin.forall_fin_two.2 ⟨rfl, rfl⟩
      have hlong : SSet.mapπ₀ (vertexFibre'.reindex _ k₁) (SSet.π₀.mk u) = HomClass'.id x := by
        rw [← hcd, ← hp, ← hq]
        exact (HomClass'.comp_triangle hX _ (𝟙 ⦋2⦌) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) (Category.comp_id _) _ _ k₁).symm
      obtain ⟨e₁, -⟩ := π₀_mk_eq_iff_related'.1 hlong
      have hd : ∀ {θ θ' : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌}, θ = θ' →
          (X.map θ.op).app (op ⦋0⦌) u.simplex = (X.map θ'.op).app _ u.simplex := by
        rintro _ _ rfl; rfl
      exact ⟨u.simplex, p, q, rfl, rfl,
        (congrArg SSet.π₀.mk (hd (θ' := frontIncl 1 1) (by ext i; fin_cases i <;> rfl))).trans
          (SSet.π₀.sound e₂),
        (congrArg SSet.π₀.mk (hd (θ' := backIncl 1 1) (by ext i; fin_cases i <;> rfl))).trans
          (SSet.π₀.sound e₀),
        SSet.π₀.sound e₁⟩
    have mem : ∀ p : (X.vertexFibre' (a := ⦋1⦌) ![x, y]) _⦋0⦌,
        SSet.π₀.mk p = edgeClass hX f → SSet.π₀.mk p.simplex = SSet.π₀.mk f := fun p hp ↦ by
      obtain ⟨e, -⟩ := π₀_mk_eq_iff_related'.1 hp
      exact SSet.π₀.sound e
    obtain ⟨g, hg, hg'⟩ := hf.out
    obtain ⟨s, p, -, hp, -, hs, -, hs'⟩ := side x y (edgeClass hX f) g hg
    obtain ⟨t, -, q, -, hq, -, ht, ht'⟩ := side y x g (edgeClass hX f) hg'
    exact ⟨⟨s, x, hs.trans (mem p hp), hs'⟩, t, y, ht.trans (mem q hq), ht'⟩

end HomotopyCategory'

end SimplicialSpace

end Canon
