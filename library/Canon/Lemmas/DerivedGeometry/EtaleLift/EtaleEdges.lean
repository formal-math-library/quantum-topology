import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Edges of animated algebras with bijective `π₀`

When passing from dg algebras to animated algebras is an equivalence, an étale edge that is
bijective on `π₀` is invertible.

* `DerivedGeometry.animatedAlgebras.isEtale_of_compStruct`: cancellation.
* `DerivedGeometry.animatedAlgebras.exists_edge_toAnimated`: every animated algebra is the target
  of an invertible edge from that of a dg algebra, naturally.
* `DerivedGeometry.animatedAlgebras.isInvertibleEdge_of_isEtale`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The morphism below an edge under `π₀` is that of its chain, up to isomorphisms. -/
theorem exists_iso_homEquiv_map_piZero {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :
    ∃ (a : nerveEquiv ((piZero k).app _ A) ≅
        (piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).obj (0 : Fin 2))
      (b : (piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).obj (1 : Fin 2) ≅
        nerveEquiv ((piZero k).app _ B)),
      nerve.homEquiv (e.map (piZero k)) = a.hom ≫
        (piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
          (homOfLE (Fin.zero_le (1 : Fin 2))) ≫ b.hom :=
  ⟨eqToIso (congrArg nerveEquiv (e.map (piZero k)).src_eq.symm),
    eqToIso (congrArg nerveEquiv (e.map (piZero k)).tgt_eq), rfl⟩

/-- A property of ring maps respecting isomorphisms holds below an edge exactly when it holds for
the map of `π₀` of the edge. -/
theorem homEquiv_map_piZero_iff {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :
    P (nerve.homEquiv (e.map (piZero k))).hom.toRingHom ↔ P (piZeroMap e.edge) := by
  obtain ⟨a, b, h⟩ := exists_iso_homEquiv_map_piZero e
  let a' := (CommAlgCat.algEquivOfIso a).toRingEquiv
  let b' := (CommAlgCat.algEquivOfIso b).toRingEquiv
  rw [h]
  refine ⟨fun hf => ?_, fun hf => hP.2 _ a' (hP.1 _ b' hf)⟩
  refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ b'.symm (hP.2 _ a'.symm hf))
  exact (b'.symm_apply_apply _).trans (congrArg _ (a'.apply_symm_apply x))

/-- The map below an edge is bijective exactly when the map of `π₀` of the edge is. -/
theorem bijective_homEquiv_map_piZero_iff {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :
    Function.Bijective (nerve.homEquiv (e.map (piZero k))).hom.toRingHom ↔
      Function.Bijective (piZeroMap e.edge) :=
  homEquiv_map_piZero_iff (P := fun f => Function.Bijective f)
    ⟨fun _ i h => i.bijective.comp h, fun _ i h => h.comp i.bijective⟩ e

/-- An edge between the targets of two étale edges out of one algebra is étale when it is
bijective on `π₀`. -/
theorem isEtale_of_compStruct {x y z : (animatedAlgebras k) _⦋0⦌} {e₀₁ : Edge x y}
    {e₁₂ : Edge y z} {e₀₂ : Edge x z} (s : Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀₁ : IsEtale e₀₁.edge)
    (h₀₂ : IsEtale e₀₂.edge) (h₁₂ : Function.Bijective (piZeroMap e₁₂.edge)) :
    IsEtale e₁₂.edge := by
  let σ : (animatedAlgebras k).obj (op ⦋2⦌) := s.simplex
  rw [← s.d₂] at h₀₁
  rw [← s.d₁] at h₀₂
  rw [← s.d₀] at h₁₂ ⊢
  let l₀ : (0 : Fin 3) ≤ 1 := Fin.zero_le _
  let l₁ : (1 : Fin 3) ≤ 2 := Fin.le_last _
  have h₁ := ((isEtale_map_iff σ (SimplexCategory.δ 2).op (i := (0 : Fin 3)) (j := 1) rfl rfl
    l₀).1 h₀₁).1.2
  have h₂ := ((isEtale_map_iff σ (SimplexCategory.δ 1).op (i := (0 : Fin 3)) (j := 2) rfl rfl
    (l₀.trans l₁)).1 h₀₂).1.2
  have hb : Function.Bijective ((piZeroChain σ).map (homOfLE l₁)).hom.toRingHom :=
    (piZeroMap_map_iff (SimplexCategory.δ 0).op σ (P := fun f => Function.Bijective f)
      ⟨fun _ i h => i.bijective.comp h, fun _ i h => h.comp i.bijective⟩ (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (1 : Fin 3)) (j' := (2 : Fin 3)) rfl rfl l₁).1 h₁₂
  refine (isEtale_map_iff σ (SimplexCategory.δ 0).op (i := (1 : Fin 3)) (j := 2) rfl rfl l₁).2
    ⟨⟨RingHom.Flat.of_bijective hb, fun n => ?_⟩, RingHom.Etale.of_bijective hb⟩
  have : RingHomCompTriple ((piZeroChain σ).map (homOfLE l₀)).hom.toRingHom
      ((piZeroChain σ).map (homOfLE l₁)).hom.toRingHom
      ((piZeroChain σ).map (homOfLE (l₀.trans l₁))).hom.toRingHom :=
    ⟨(congrArg (·.hom.toRingHom) ((piZeroChain σ).map_comp (homOfLE l₀) (homOfLE l₁))).symm⟩
  have e : homotopyGroupMap n σ (l₀.trans l₁) =
      (homotopyGroupMap n σ l₁).comp (homotopyGroupMap n σ l₀) :=
    LinearMap.ext fun t => Subtype.ext
      (congrArg (·.hom t.1) ((sphereClasses n σ).map_comp (homOfLE l₀) (homOfLE l₁)))
  exact LinearMap.IsSemilinearBaseChange.of_bijective hb
    (LinearMap.IsSemilinearBaseChange.bijective_of_comp hb (h₁ n) (e ▸ h₂ n))

/-- A flat edge that is bijective on `π₀` is bijective on homotopy groups. -/
theorem bijective_homotopyGroupMap_of_isFlat {σ : (animatedAlgebras k).obj (op ⦋1⦌)}
    (hσ : IsFlat σ) (hb : Function.Bijective (piZeroMap σ)) (n : ℕ) :
    Function.Bijective (homotopyGroupMap n σ (Fin.zero_le (1 : Fin 2))) :=
  LinearMap.IsSemilinearBaseChange.bijective_of_comp (f := LinearMap.id)
    (χ := piZeroMap σ) hb
    (LinearMap.IsSemilinearBaseChange.of_bijective Function.bijective_id Function.bijective_id)
    (by rw [LinearMap.comp_id]; exact hσ.2 n)

private theorem edge_map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X _⦋0⦌}
    (e : Edge x y) : (e.map (f ≫ g)).edge = g.app (op ⦋1⦌) (e.map f).edge :=
  NatTrans.comp_app_apply f g (op ⦋1⦌) e.edge

private theorem bijective_homotopyGroupMap_of_eq {σ τ : (animatedAlgebras k).obj (op ⦋1⦌)}
    (h : σ = τ) (hσ : IsEtale σ) (hb : Function.Bijective (piZeroMap σ)) (n : ℕ) :
    Function.Bijective (homotopyGroupMap n τ (Fin.zero_le (1 : Fin 2))) :=
  h ▸ bijective_homotopyGroupMap_of_isFlat hσ.1 hb n

variable [Algebra ℚ k]

open CommDGAlgCat in
/-- A map of algebras along a simplex that is bijective on homotopy groups is bijective on
homology. -/
theorem isHomologyBijective_of_bijective_homotopyGroupMap (σ : (DGAlgebra k).obj (op ⦋1⦌))
    (h : ∀ n, Function.Bijective (homotopyGroupMap n
      ((toAnimated k).app (op ⦋1⦌) σ) (Fin.zero_le (1 : Fin 2)))) :
    IsHomologyBijective (simplexMap σ (Fin.zero_le (1 : Fin 2))) := by
  refine isHomologyBijective_of_bijective_homologyModuleMap _ fun n => ?_
  obtain hn | ⟨N, rfl⟩ : n < 0 ∨ ∃ N : ℕ, n = N :=
    (lt_or_ge n 0).imp id fun hn => ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
  · have hzero : ∀ (A : SemifreeObj k) (z : A.1.homologyModule n), z = 0 := fun A z => by
      obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ z
      obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
      rw [show c = 0 from Subtype.ext (G.eq_zero_of_neg hn c.2.1), map_zero]
    exact ⟨fun p q _ => (hzero _ p).trans (hzero _ q).symm,
      fun q => ⟨0, (hzero _ _).trans (hzero _ q).symm⟩⟩
  · exact bijective_homologyModuleMap_of_homotopyGroupMap σ N _ (h N)

/-- An edge of dg algebras whose animated edge is bijective on homotopy groups is invertible. -/
theorem isInvertibleEdge_of_bijective {x y : (DGAlgebra k) _⦋0⦌} (e : Edge x y)
    (h : ∀ n, Function.Bijective (homotopyGroupMap n
      ((toAnimated k).app (op ⦋1⦌) e.edge) (Fin.zero_le (1 : Fin 2)))) :
    InfinityCat.IsInvertibleEdge e := by
  let σ : (DGAlgebra k).obj (op ⦋1⦌) := e.edge
  refine isInvertibleEdge_of_edge_eq ?_
    (isHomologyBijective_of_bijective_homotopyGroupMap σ h).isInvertibleEdge
  rw [show homOfMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) =
    simplexHom σ (Fin.zero_le (1 : Fin 2)) from Subtype.ext (simplexHom_eq σ _).symm]
  exact (CoherentNerve.eq_ofOrderFunctor_mk₁ (simplexFunctor σ)).symm

omit [Algebra ℚ k] in
/-- Every animated algebra receives an invertible edge from that of a dg algebra, and these
edges are natural in the homotopy category. -/
theorem exists_edge_toAnimated (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ (G : animatedAlgebras k ⟶ DGAlgebra k)
      (ε : ∀ A : (animatedAlgebras k) _⦋0⦌, Edge ((G ≫ toAnimated k).app _ A) A),
      (∀ A, InfinityCat.IsInvertibleEdge (ε A)) ∧
      ∀ {A B : (animatedAlgebras k) _⦋0⦌} (r : Edge A B),
        homMk (V := (truncation 2).obj (animatedAlgebras k))
              (r.map (G ≫ toAnimated k)).toTruncated ≫
            homMk (V := (truncation 2).obj (animatedAlgebras k)) (ε B).toTruncated =
          homMk (V := (truncation 2).obj (animatedAlgebras k)) (ε A).toTruncated ≫
            homMk (V := (truncation 2).obj (animatedAlgebras k)) r.toTruncated := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, -, G, -, H, h₀, h₁, hH⟩ := hT
  refine ⟨G, fun A => componentEdge H (q₀ := G ≫ toAnimated k) (q₁ := 𝟙 _) h₀ h₁ A,
    fun A => isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const A) (𝟙 Δ[1]) ≫ H))) (component_eq_app_σ H A)
        (hH A), fun {A B} r => ?_⟩
  have key : ∀ {q₀ q₁ : animatedAlgebras k ⟶ animatedAlgebras k} (h₀ : ι₀ ≫ H = q₀)
      (h₁ : ι₁ ≫ H = q₁),
      homMk (V := (truncation 2).obj (animatedAlgebras k)) (r.map q₀).toTruncated ≫
          homMk (V := (truncation 2).obj (animatedAlgebras k))
            (componentEdge H h₀ h₁ B).toTruncated =
        homMk (V := (truncation 2).obj (animatedAlgebras k))
            (componentEdge H h₀ h₁ A).toTruncated ≫
          homMk (V := (truncation 2).obj (animatedAlgebras k)) (r.map q₁).toTruncated := by
    rintro _ _ rfl rfl
    exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyUpper H r⟩).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyLower H r⟩).symm
  exact key h₀ h₁

/-- **An étale edge bijective on `π₀` is invertible.** -/
theorem isInvertibleEdge_of_isEtale (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B : (animatedAlgebras k) _⦋0⦌} (r : Edge A B) (hr : IsEtale r.edge)
    (hb : Function.Bijective (piZeroMap r.edge)) : InfinityCat.IsInvertibleEdge r := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, ε, hε, hnat⟩ := exists_edge_toAnimated hT
  let r' := r.map (G ≫ toAnimated k)
  let cls : ∀ {X Y : (animatedAlgebras k) _⦋0⦌}, Edge X Y → _ := fun e =>
    homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated
  have hiB : IsIso (cls (ε B)) := (SSet.isInvertibleEdge_iff_isIso_homMk (ε B)).1
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hε B))
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (inv (cls (ε B)))
  have hji : InfinityCat.IsInvertibleEdge j :=
    (InfinityCat.isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk j).2
      (by rw [hj]; infer_instance))
  have hr' : IsEtale r'.edge := IsEtale.of_homMk_eq (hε A) hji (by
    rw [← Category.assoc, ← hnat r, hj, Category.assoc]
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (IsIso.hom_inv_id _).symm)) hr
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (cls (ε A) ≫ cls r)
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff (ε A) r g).2 hg.symm
  obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff r' (ε B) g).2 ((hnat r).trans hg.symm)
  have hbε : ∀ X, IsIso (nerve.homEquiv ((ε X).map (piZero k))) := fun X =>
    (isInvertibleEdge_iff_isIso_homEquiv _).1 ((hε X).map _)
  have hbr : Function.Bijective (piZeroMap r'.edge) := by
    refine (bijective_homEquiv_map_piZero_iff r').1 ?_
    have : IsIso (nerve.homEquiv (r.map (piZero k))) := by
      have := (bijective_homEquiv_map_piZero_iff r).2 hb
      exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ this)).isIso_hom
    have h₁ := nerve.homEquiv_comp (s₁.map (piZero k))
    have h₂ := nerve.homEquiv_comp (s₂.map (piZero k))
    have := hbε A
    have := hbε B
    have : IsIso (nerve.homEquiv (r'.map (piZero k))) := by
      refine (isIso_comp_right_iff _ (nerve.homEquiv ((ε B).map (piZero k)))).1 ?_
      rw [h₂, ← h₁]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso (nerve.homEquiv (r'.map (piZero k)))
  have h₃ : InfinityCat.IsInvertibleEdge (r.map G) := isInvertibleEdge_of_bijective (r.map G)
    (bijective_homotopyGroupMap_of_eq (edge_map_comp G (toAnimated k) r) hr' hbr)
  have : IsIso (cls r') := (SSet.isInvertibleEdge_iff_isIso_homMk r').1
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 (h₃.map (toAnimated k)))
  have hiA : IsIso (cls (ε A)) := (SSet.isInvertibleEdge_iff_isIso_homMk (ε A)).1
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hε A))
  refine (InfinityCat.isInvertibleEdge_iff_edge _).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk r).2 ?_)
  have : IsIso (cls (ε A) ≫ cls r) := by
    rw [← hnat r]
    infer_instance
  exact IsIso.of_isIso_comp_left (cls (ε A)) (cls r)

end DerivedGeometry.animatedAlgebras

end
