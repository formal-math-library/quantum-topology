import Canon.Lemmas.DerivedGeometry.Postnikov.UniversalTruncations
import Canon.Lemmas.LanglandsSpectral.LS.Laft.ConvergentOfPostnikovLocal

/-!
# The Postnikov tower of an animated algebra

Every animated algebra has a Postnikov tower, functorially, and it is unique up to natural
equivalence: a diagram of the shape of a tower is a Postnikov tower exactly when it is equivalent to
the functorial tower of its apex.

## Main results

* `DerivedGeometry.exists_isPostnikovTower_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open LanglandsSpectral

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k] {T T' : towerShape.{u} ⟶ animatedAlgebras k}

/-- Postnikov towers are recognised by the classes of maps from spheres. -/
theorem isPostnikovTower_iff_classesIso : IsPostnikovTower T ↔ ∀ n,
    IsTruncated n (T.app _ (stageVertex n)) ∧ ∀ i ≤ n, ClassesIso i (T.app _ (towerEdge n)) := by
  refine forall_congr' fun n => (isTruncationEdge_iff_classesIso
    (e := Edge.mk' (T.app _ (towerEdge n)))).trans (and_congr_left fun _ => iff_of_eq ?_)
  rw [← δ_zero_towerEdge, SSet.δ_naturality_apply]

/-- A diagram that is naturally equivalent to a Postnikov tower is one. -/
theorem animatedAlgebras.IsPostnikovTower.of_areNaturallyEquivalent (hT : IsPostnikovTower T)
    (h : AreNaturallyEquivalent T T') : IsPostnikovTower T' :=
  isPostnikovTower_iff_classesIso.2 fun n =>
    ⟨fun i hi => (subsingleton_homotopyGroup_iff_of_areNaturallyEquivalent i h _).1
      ((isPostnikovTower_iff_classesIso.1 hT n).1 i hi),
      fun i hi => (classesIso_app_iff_of_areNaturallyEquivalent i h _).1
        ((isPostnikovTower_iff_classesIso.1 hT n).2 i hi)⟩

variable (k) in
/-- **The Postnikov tower of an animated algebra.** There is a functorial tower below the animated
algebras, and a diagram is a Postnikov tower exactly when it is naturally equivalent to this tower
at its apex. -/
theorem exists_isPostnikovTower_iff :
    ∃ Ψ : animatedAlgebras k ⊗ towerShape.{u} ⟶ animatedAlgebras k,
      lift (𝟙 _) (SSet.const apexVertex) ≫ Ψ = 𝟙 _ ∧
        ∀ T : towerShape.{u} ⟶ animatedAlgebras k, IsPostnikovTower T ↔
          AreNaturallyEquivalent (lift (SSet.const (T.app _ apexVertex)) (𝟙 _) ≫ Ψ) T := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Ψ, h⟩ := exists_postnikovTowers.{u} k
  have h₀ : lift (𝟙 _) (SSet.const apexVertex) ≫ Ψ = 𝟙 _ := by
    refine Eq.trans ?_ (h 0).1
    rw [← Category.assoc, (ends_whiskerLeft_yonedaEquiv_symm _).1, δ_one_towerEdge]
  have htower (A) : IsPostnikovTower (lift (SSet.const A) (𝟙 _) ≫ Ψ) := fun n =>
    (congrArg (fun x => IsTruncationEdge n (Ψ.app (op ⦋1⦌) (x, towerEdge n)))
      (LanglandsSpectral.const_app_edge A (towerEdge n))).mpr ((h n).2 A)
  refine ⟨Ψ, h₀, fun T => ⟨fun hT => ?_, (htower _).of_areNaturallyEquivalent⟩⟩
  let D : towerShape.{u} ⊗ towerShape.{u} ⟶ animatedAlgebras k := (T ▷ _) ≫ Ψ
  have hD : lift (𝟙 _) (SSet.const apexVertex) ≫ D = T := by
    rw [lift_whiskerRight_assoc, Category.id_comp]
    refine Eq.trans ?_ ((congrArg (T ≫ ·) h₀).trans (Category.comp_id T))
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have comp (a : towerShape.{u} _⦋0⦌) :
      SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ fst towerShape.{u} Δ[1]) =
        towerShape.{u}.σ 0 a := by
    rw [lift_fst]
    exact LanglandsSpectral.const_app_edge (X := Δ[1]) a (stdSimplex.objEquiv.symm (𝟙 _))
  have hδ (j : Fin 2) (w : (towerShape.{u} ⊗ towerShape.{u} : SSet.{u + 1}) _⦋1⦌) :
      (animatedAlgebras k).δ j (D.app _ w) = D.app _ ((towerShape.{u} ⊗ towerShape.{u}).δ j w) :=
    (SSet.δ_naturality_apply D j w).symm
  -- the rows of `D` are the towers of the values of `T`, and the column at the apex is `T`
  have hrow (n : ℕ) (v : towerShape.{u} _⦋0⦌) :
      IsTruncationEdge n (D.app (op ⦋1⦌) (towerShape.{u}.σ 0 v, towerEdge n)) := by
    have hv := (h n).2 (T.app _ v)
    rwa [← SSet.σ_naturality_apply] at hv
  have hstage (n : ℕ) (v : towerShape.{u} _⦋0⦌) :
      IsTruncated n (D.app (op ⦋0⦌) (v, stageVertex n)) := by
    have hv := (congrArg (IsTruncated n) (hδ 0 _)).mp (hrow n v).1
    exact (congrArg (fun w => IsTruncated n (D.app (op ⦋0⦌) w)) (Prod.ext
      (SSet.δ_comp_σ_self_apply (S := towerShape.{u}) (0 : Fin 1) v) (δ_zero_towerEdge n))).mp hv
  have hcol (x : towerShape.{u} _⦋1⦌) : D.app (op ⦋1⦌) (x, towerShape.{u}.σ 0 apexVertex) =
      T.app _ x := by
    rw [← LanglandsSpectral.const_app_edge apexVertex x]
    exact congrArg (fun φ => φ.app (op ⦋1⦌) x) hD
  have hapex (v : towerShape.{u} _⦋0⦌) : D.app (op ⦋0⦌) (v, apexVertex) = T.app _ v := by
    conv_lhs => rw [← InfinityCat.const_app_vertex (K := towerShape.{u}) apexVertex v]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) v) hD
  have hinv {x y : towerShape.{u} _⦋1⦌} {x₀ x₁ y₀ y₁ : towerShape.{u} _⦋0⦌} (n : ℕ)
      (hx₀ : towerShape.{u}.δ 1 x = x₀) (hx₁ : towerShape.{u}.δ 0 x = x₁)
      (hy₀ : towerShape.{u}.δ 1 y = y₀) (hy₁ : towerShape.{u}.δ 0 y = y₁)
      (h₀ : IsTruncated n (D.app (op ⦋0⦌) (x₀, y₀))) (h₁ : IsTruncated n (D.app (op ⦋0⦌) (x₁, y₁)))
      (hi : ∀ i ≤ n, ClassesIso i (D.app (op ⦋1⦌) (x, y))) :
      InfinityCat.IsInvertibleEdge (Edge.mk' (D.app (op ⦋1⦌) (x, y))) := by
    subst hx₀ hx₁ hy₀ hy₁
    exact isInvertibleEdge_of_isTruncated ((congrArg (IsTruncated n) (hδ 1 _)).mpr h₀)
      ((congrArg (IsTruncated n) (hδ 0 _)).mpr h₁) hi
  have hpt : InfinityCat.IsInvertibleEdge (Edge.mk' (D.app (op ⦋1⦌)
      (towerShape.{u}.σ 0 apexVertex, towerShape.{u}.σ 0 apexVertex))) :=
    isInvertibleEdge_of_edge_eq (f := Edge.id (D.app (op ⦋0⦌) (apexVertex, apexVertex)))
      (SSet.σ_naturality_apply D 0 _).symm (InfinityCat.isInvertibleEdge_id _)
  have hσ₁ (v : towerShape.{u} _⦋0⦌) : towerShape.{u}.δ 1 (towerShape.{u}.σ 0 v) = v :=
    SSet.δ_comp_σ_succ_apply (S := towerShape.{u}) (0 : Fin 1) v
  have hσ₀ (v : towerShape.{u} _⦋0⦌) : towerShape.{u}.δ 0 (towerShape.{u}.σ 0 v) = v :=
    SSet.δ_comp_σ_self_apply (S := towerShape.{u}) (0 : Fin 1) v
  have hrow' (n i : ℕ) (hi : i ≤ n) (v : towerShape.{u} _⦋0⦌) :
      ClassesIso i (D.app (op ⦋1⦌) (towerShape.{u}.σ 0 v, towerEdge n)) :=
    ((isTruncationEdge_iff_classesIso (e := Edge.mk' _)).1 (hrow n v)).2 i hi
  have h₁ : AreNaturallyEquivalent T (lift (𝟙 _) (𝟙 _) ≫ D) := by
    refine ⟨lift (fst _ _) apexHomotopy ≫ D, ?_, ?_, fun a => ?_⟩
    · rw [comp_lift_assoc, ι₀_fst, ι₀_apexHomotopy, hD]
    · rw [comp_lift_assoc, ι₁_fst, ι₁_apexHomotopy]
    · rw [comp_lift_assoc]
      change InfinityCat.IsInvertibleEdge (Edge.mk' (D.app _
        (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ fst _ _),
          SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ apexHomotopy))))
      rw [comp]
      rcases component_apexHomotopy a with ⟨rfl, e⟩ | ⟨n, rfl, e⟩ <;> rw [e]
      · exact hpt
      · exact hinv n (hσ₁ _) (hσ₀ _) (δ_one_towerEdge n) (δ_zero_towerEdge n)
          ((hapex _).symm ▸ (isPostnikovTower_iff_classesIso.1 hT n).1) (hstage n _)
            fun i hi => hrow' n i hi _
  have h₂ : AreNaturallyEquivalent (lift (SSet.const (T.app _ apexVertex)) (𝟙 _) ≫ Ψ)
      (lift (𝟙 _) (𝟙 _) ≫ D) := by
    refine ⟨lift apexHomotopy (fst _ _) ≫ D, ?_, ?_, fun a => ?_⟩
    · rw [comp_lift_assoc, ι₀_fst, ι₀_apexHomotopy, lift_whiskerRight_assoc, SSet.const_comp]
    · rw [comp_lift_assoc, ι₁_fst, ι₁_apexHomotopy]
    · rw [comp_lift_assoc]
      change InfinityCat.IsInvertibleEdge (Edge.mk' (D.app _
        (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ apexHomotopy),
          SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ fst _ _))))
      rw [comp]
      rcases component_apexHomotopy a with ⟨rfl, e⟩ | ⟨n, rfl, e⟩ <;> rw [e]
      · exact hpt
      · exact hinv n (δ_one_towerEdge n) (δ_zero_towerEdge n) (hσ₁ _) (hσ₀ _) (hstage n _)
          (hstage n _) fun i hi => classesIso_square_edge i D (towerEdge n) (towerEdge n)
            (δ_one_towerEdge n) (δ_zero_towerEdge n) (δ_one_towerEdge n) (δ_zero_towerEdge n)
            (hrow' n i hi _) (hrow' n i hi _)
            ((hcol _).symm ▸ (isPostnikovTower_iff_classesIso.1 hT n).2 i hi)
  exact h₂.trans h₁.symm

end DerivedGeometry
