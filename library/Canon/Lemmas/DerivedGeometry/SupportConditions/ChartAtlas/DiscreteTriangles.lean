import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.UnderVertex.Initial

/-!
# Triangles over maps of discrete algebras

The mapping spaces between discrete animated algebras are discrete: a triangle on edges of maps of
algebras is homotopic, relative to its sides, to the image of the commutative triangle of these
maps.  So in a left fibration over animated algebras an equation of composites of edges over maps
of algebras is witnessed by a triangle over the image of the triangle of the maps.

## Main results

* `SSet.leftFibrations.nonempty_compStruct_parallel`: parallel edges with one image are homotopic.
* `DerivedGeometry.exists_tetrahedron_discreteTriangle`: the triangles of discrete algebras.
* `DerivedGeometry.exists_triangle_over_discrete`: triangles over triangles of maps.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace SSet

/-- Over a strictly Segal base, edges of a left fibration with an initial vertex that have the
same ends and the same image are homotopic. -/
theorem leftFibrations.nonempty_compStruct_parallel {X B : SSet.{u}} {q : X ⟶ B}
    [B.IsStrictSegal] (hq : leftFibrations q) {v : X _⦋0⦌} (hv : IsStronglyInitial v)
    {y y' : X _⦋0⦌} (w w' : Edge y y') (h : q.app _ w.edge = q.app _ w'.edge) :
    Nonempty (Edge.CompStruct w (Edge.id y') w') := by
  have := hq.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨τ, h₂, h₁, hτ⟩ := hq.exists_triangle w.edge w'.edge (B.σ 1 (q.app _ w.edge))
    (w.src_eq.trans w'.src_eq.symm) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h)
  let l : Edge y' y' := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) h₂).trans w.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) h₁).trans w'.tgt_eq))
  have hl : q.app _ l.edge = B.σ 0 (q.app _ y') := by
    change q.app _ (X.δ 0 τ) = _
    refine (δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
        (congrArg (B.σ 0) ?_)))
    rw [← δ_naturality_apply q, w.tgt_eq]
  obtain ⟨t⟩ := hq.nonempty_compStruct_vertical hv l (Edge.id y') hl
    (σ_naturality_apply q 0 y')
  have hid : Truncated.HomotopyCategory.homMk (V := (truncation 2).obj X) l.toTruncated = 𝟙 _ := by
    have e := (TwoCells.nonempty_compStruct_iff l (Edge.id y') (Edge.id y')).1 ⟨t⟩
    exact (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).symm.trans e).trans (Truncated.HomotopyCategory.homMk_id _)
  have e := (TwoCells.nonempty_compStruct_iff w l w').1 ⟨Edge.CompStruct.mk τ h₂ rfl h₁⟩
  refine (TwoCells.nonempty_compStruct_iff w (Edge.id y') w').2 ?_
  rw [hid] at e
  exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans e

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The image of the commutative triangle of two maps of algebras. -/
abbrev discreteTriangle {R S T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T) :
    (animatedAlgebras k) _⦋2⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₂ φ ψ)

section Faces

variable {R S T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T)

/-- The first side of a triangle of maps. -/
theorem δ_two_discreteTriangle :
    (animatedAlgebras k).δ 2 (discreteTriangle φ ψ) = (discreteEdge φ).edge := by
  refine (δ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 2 _).symm.trans ?_
  exact congrArg _ (nerve.δ₂_mk₂_eq φ ψ)

/-- The second side of a triangle of maps. -/
theorem δ_zero_discreteTriangle :
    (animatedAlgebras k).δ 0 (discreteTriangle φ ψ) = (discreteEdge ψ).edge := by
  refine (δ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 _).symm.trans ?_
  exact congrArg _ (nerve.δ₀_mk₂_eq φ ψ)

/-- The long side of a triangle of maps. -/
theorem δ_one_discreteTriangle :
    (animatedAlgebras k).δ 1 (discreteTriangle φ ψ) = (discreteEdge (φ ≫ ψ)).edge := by
  refine (δ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 1 _).symm.trans ?_
  exact congrArg _ (nerve.δ₁_mk₂_eq φ ψ)

/-- The degenerate triangle at the end of the edge of a map. -/
theorem σ_one_discreteEdge :
    (animatedAlgebras k).σ 1 (discreteEdge φ).edge = discreteTriangle φ (𝟙 S) := by
  refine (σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 1 _).symm.trans (congrArg _ ?_)
  refine SSet.ext_two_of_isStrictSegal ?_ ?_
  · rw [nerve.δ₂_mk₂_eq]
    exact δ_comp_σ_succ_apply (i := (1 : Fin 2)) _
  · rw [nerve.δ₀_mk₂_eq]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end Faces

/-- **Triangles of discrete algebras.**  A triangle whose sides are the edges of maps of algebras
is homotopic, relative to its sides, to the image of the triangle of these maps. -/
theorem exists_tetrahedron_discreteTriangle {R S T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T)
    (τ : (animatedAlgebras k) _⦋2⦌) (h₂ : (animatedAlgebras k).δ 2 τ = (discreteEdge φ).edge)
    (h₀ : (animatedAlgebras k).δ 0 τ = (discreteEdge ψ).edge)
    (h₁ : (animatedAlgebras k).δ 1 τ = (discreteEdge (φ ≫ ψ)).edge) :
    ∃ Z : (animatedAlgebras k) _⦋3⦌, (animatedAlgebras k).δ 3 Z = τ ∧
      (animatedAlgebras k).δ 2 Z = discreteTriangle φ ψ ∧
      (animatedAlgebras k).δ 1 Z = discreteTriangle (φ ≫ ψ) (𝟙 T) ∧
      (animatedAlgebras k).δ 0 Z = discreteTriangle ψ (𝟙 T) := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have := animatedAlgebras.quasicategory k
  let A := animatedAlgebras k
  let G := animatedAlgebras.ofAlgebraFunctor k
  let a : A _⦋0⦌ := discreteVertex R
  let q := underVertex.forget a
  have hq : leftFibrations q := underVertex.leftFibrations_forget a
  obtain ⟨v, hv, -⟩ := adj.exists_isStronglyInitial_pullback q hq
    (underVertex.isStronglyInitial_idVertex a)
  have hsnd : leftFibrations (pullback.snd q G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq
  have hfirst : ∀ (e : A _⦋1⦌), A.δ 1 e = a →
      A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = a := fun e he => by
    refine Eq.trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => A.map f.op e) ?_) he
    ext i : 3
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have hfirst₂ : ∀ (s : A _⦋2⦌), A.δ 1 (A.δ 2 s) = a →
      A.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s = a := fun s hs => by
    rw [← hfirst _ hs]
    refine Eq.trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ => A.map f.op s) ?_)
      (Functor.map_comp_apply A _ _ _)
    ext i : 3
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  let sS : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm S
  let sT : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm T
  let yv : (underVertex a) _⦋0⦌ := ⟨(discreteEdge φ).edge, hfirst _ (discreteEdge φ).src_eq⟩
  let yv' : (underVertex a) _⦋0⦌ :=
    ⟨(discreteEdge (φ ≫ ψ)).edge, hfirst _ (discreteEdge (φ ≫ ψ)).src_eq⟩
  have hyv : q.app _ yv = G.app _ sS :=
    (underVertex.forget_app_eq_δ yv).trans (discreteEdge φ).tgt_eq
  have hyv' : q.app _ yv' = G.app _ sT :=
    (underVertex.forget_app_eq_δ yv').trans (discreteEdge (φ ≫ ψ)).tgt_eq
  let y := pullbackSimplex (f := q) (g := G) yv sS hyv
  let y' := pullbackSimplex (f := q) (g := G) yv' sT hyv'
  have hy₁ : (pullback.fst q G).app (op ⦋0⦌) y = yv := fst_pullbackSimplex _ _ hyv
  have hy₂ : (pullback.snd q G).app (op ⦋0⦌) y = sS := snd_pullbackSimplex _ _ hyv
  have hy₁' : (pullback.fst q G).app (op ⦋0⦌) y' = yv' := fst_pullbackSimplex _ _ hyv'
  have hy₂' : (pullback.snd q G).app (op ⦋0⦌) y' = sT := snd_pullbackSimplex _ _ hyv'
  have edge : ∀ s : A _⦋2⦌, A.δ 2 s = (discreteEdge φ).edge → A.δ 0 s = (discreteEdge ψ).edge →
      A.δ 1 s = (discreteEdge (φ ≫ ψ)).edge → ∃ w : Edge y y',
        ((pullback.fst q G).app _ w.edge).1 = s ∧
        (pullback.snd q G).app _ w.edge = (nerve.edgeMk ψ).edge := by
    intro s e₂ e₀ e₁
    let z : (underVertex a) _⦋1⦌ :=
      ⟨s, hfirst₂ s ((congrArg (A.δ 1) e₂).trans (discreteEdge φ).src_eq)⟩
    have hz : q.app _ z = G.app _ (nerve.edgeMk ψ).edge :=
      (underVertex.forget_app_eq_δ z).trans e₀
    refine ⟨Edge.mk (pullbackSimplex z (nerve.edgeMk ψ).edge hz) ?_ ?_, ?_,
      snd_pullbackSimplex _ _ hz⟩
    · refine pullbackSimplex_ext ?_ ?_
      · refine (δ_naturality_apply _ 1 _).trans (Eq.trans ?_ hy₁.symm)
        rw [fst_pullbackSimplex]
        exact Subtype.ext ((underVertex.δ_val 1 z).trans e₂)
      · refine (δ_naturality_apply _ 1 _).trans (Eq.trans ?_ hy₂.symm)
        rw [snd_pullbackSimplex]
        exact (nerve.edgeMk ψ).src_eq
    · refine pullbackSimplex_ext ?_ ?_
      · refine (δ_naturality_apply _ 0 _).trans (Eq.trans ?_ hy₁'.symm)
        rw [fst_pullbackSimplex]
        exact Subtype.ext ((underVertex.δ_val 0 z).trans e₁)
      · refine (δ_naturality_apply _ 0 _).trans (Eq.trans ?_ hy₂'.symm)
        rw [snd_pullbackSimplex]
        exact (nerve.edgeMk ψ).tgt_eq
    · exact congrArg Subtype.val (fst_pullbackSimplex _ _ hz)
  obtain ⟨w, hw, hwψ⟩ := edge τ h₂ h₀ h₁
  obtain ⟨w', hw', hwψ'⟩ := edge (discreteTriangle φ ψ) (δ_two_discreteTriangle φ ψ)
    (δ_zero_discreteTriangle φ ψ) (δ_one_discreteTriangle φ ψ)
  obtain ⟨t⟩ := hsnd.nonempty_compStruct_parallel hv w w' (hwψ.trans hwψ'.symm)
  let Z : (underVertex a) _⦋2⦌ := (pullback.fst q G).app _ t.simplex
  have face : ∀ i : Fin 3, A.δ i.succ Z.1 =
      ((pullback.fst q G).app _ ((pullback q G : SSet.{u + 1}).δ i t.simplex)).1 := fun i => by
    rw [δ_naturality_apply]
    exact (underVertex.δ_val i Z).symm
  refine ⟨Z.1, ?_, ?_, ?_, ?_⟩
  · exact (face 2).trans ((congrArg (fun e => ((pullback.fst q G).app _ e).1) t.d₂).trans hw)
  · exact (face 1).trans ((congrArg (fun e => ((pullback.fst q G).app _ e).1) t.d₁).trans hw')
  · refine (face 0).trans ((congrArg (fun e => ((pullback.fst q G).app _ e).1) t.d₀).trans ?_)
    rw [Edge.id_edge, σ_naturality_apply, hy₁']
    refine Eq.trans ?_ (σ_one_discreteEdge (φ ≫ ψ))
    change A.map (underVertex.cons (SimplexCategory.σ (0 : Fin 1))).op (discreteEdge (φ ≫ ψ)).edge =
      A.map (SimplexCategory.σ (1 : Fin 2)).op (discreteEdge (φ ≫ ψ)).edge
    refine congrArg (fun f : ⦋2⦌ ⟶ ⦋1⦌ => A.map f.op (discreteEdge (φ ≫ ψ)).edge) ?_
    ext i : 3
    fin_cases i <;> rfl
  · refine (underVertex.forget_app_eq_δ Z).symm.trans ?_
    refine (app_fst_pullback q G t.simplex).trans (congrArg (G.app _) ?_)
    refine SSet.ext_two_of_isStrictSegal ?_ ?_
    · rw [← δ_naturality_apply, t.d₂, hwψ, nerve.δ₂_mk₂_eq]
      rfl
    · rw [← δ_naturality_apply, t.d₀, Edge.id_edge, σ_naturality_apply, hy₂',
        nerve.δ₀_mk₂_eq]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Composites over maps of algebras.**  In a left fibration, an equation of composites of edges
over maps of algebras is witnessed over the triangle of these maps. -/
theorem exists_triangle_over_discrete {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    (hp : leftFibrations p) [Quasicategory P] {x y z : P _⦋0⦌} {R S T : CommAlgCat.{u} k}
    {φ : R ⟶ S} {ψ : S ⟶ T} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (ha : p.app _ a.edge = (discreteEdge φ).edge) (hb : p.app _ b.edge = (discreteEdge ψ).edge)
    (hc : p.app _ c.edge = (discreteEdge (φ ≫ ψ)).edge)
    (h : Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) a.toTruncated ≫
        Truncated.HomotopyCategory.homMk b.toTruncated =
      Truncated.HomotopyCategory.homMk c.toTruncated) :
    ∃ s : P _⦋2⦌, P.δ 2 s = a.edge ∧ P.δ 0 s = b.edge ∧ P.δ 1 s = c.edge ∧
      p.app _ s = discreteTriangle φ ψ := by
  obtain ⟨s₀⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  obtain ⟨Z, e₃, e₂, e₁, e₀⟩ := exists_tetrahedron_discreteTriangle φ ψ (p.app _ s₀.simplex)
    (by rw [← δ_naturality_apply, s₀.d₂, ha]) (by rw [← δ_naturality_apply, s₀.d₀, hb])
    (by rw [← δ_naturality_apply, s₀.d₁, hc])
  have := hp.innerFibration
  have hσ₂ : ∀ e : P _⦋1⦌, P.δ 2 (P.σ 1 e) = e := fun e =>
    δ_comp_σ_succ_apply (i := (1 : Fin 2)) e
  have hσ₁ : ∀ e : P _⦋1⦌, P.δ 1 (P.σ 1 e) = e := fun e =>
    δ_comp_σ_self_apply (i := (1 : Fin 2)) e
  have hσ₀ : ∀ e : P _⦋1⦌, P.δ 0 (P.σ 1 e) = P.σ 0 (P.δ 0 e) := fun e =>
    δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl e
  obtain ⟨W, hW₀, hW₁, hW₃, hW⟩ := exists_tetrahedron_over₂ p (P.σ 1 b.edge) (P.σ 1 c.edge)
    s₀.simplex (by rw [hσ₂, s₀.d₁]) (by rw [hσ₂, s₀.d₀])
    (by rw [hσ₀, hσ₀, b.tgt_eq, c.tgt_eq]) Z
    (by rw [e₀, σ_naturality_apply, hb, σ_one_discreteEdge])
    (by rw [e₁, σ_naturality_apply, hc, σ_one_discreteEdge]) e₃
  refine ⟨P.δ 2 W, ?_, ?_, ?_, by rw [δ_naturality_apply, hW, e₂]⟩
  · exact (δ_comp_δ_apply (i := (2 : Fin 3)) (j := 2) le_rfl W).symm.trans
      ((congrArg (P.δ 2) hW₃).trans s₀.d₂)
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) W).trans
      ((congrArg (P.δ 1) hW₀).trans (hσ₁ _))
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl W).trans
      ((congrArg (P.δ 1) hW₁).trans (hσ₁ _))

end DerivedGeometry
