/-
Cylinders under an edge whose index is an epimorphism.
-/
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.InfinityCat.NerveSlice

/-!
# Cylinders under a chain of length one in pointed sets

A cylinder from a chain `a ⟶ b` of pointed sets to a family of targets is a family of maps out of
`b`, natural in the targets.  If `a ⟶ b` is an epimorphism it is determined by the composites out
of `a`, and it exists as soon as these factor through `b` (compare Lurie, *Higher topos theory*,
2.4.1.10).

## Main results

* `FieldTheoryResults.DefectTriple.InertCylinders.exists_factor`, `InertCylinders.ext`,
  `InertCylinders.exists_cylinder`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.InertCylinders

variable (T : ComposableArrows FinPtd.{u} 1) {X : SSet.{u}}

/-- An edge factors through the map of `T`. -/
def Factors (e : ComposableArrows FinPtd.{u} 1) : Prop :=
  ∃ (y : FinPtd.{u}) (g : T.obj 1 ⟶ y), e = ComposableArrows.mk₁ (T.hom ≫ g)

/-- The edge of a cylinder at a vertex. -/
abbrev edgeAt {Z : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Z) (x : X _⦋0⦌) : Z _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ H)

/-- Composites have the same edge when their two parts do. -/
theorem mk₁_comp_congr {a a' b b' c c' : FinPtd.{u}} {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c}
    {g' : b' ⟶ c'} (hf : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f')
    (hg : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') :
    ComposableArrows.mk₁ (f ≫ g) = ComposableArrows.mk₁ (f' ≫ g') := by
  obtain rfl : a = a' := congrArg (fun e : ComposableArrows FinPtd.{u} 1 => e.obj 0) hf
  obtain rfl : b = b' := congrArg (fun e : ComposableArrows FinPtd.{u} 1 => e.obj 1) hf
  obtain rfl : c = c' := congrArg (fun e : ComposableArrows FinPtd.{u} 1 => e.obj 1) hg
  rw [mk₁_injective hf, mk₁_injective hg]

/-- An identification of the sources does not change an edge. -/
theorem mk₁_eqToHom_comp {a a' b : FinPtd.{u}} (h : a' = a) (k : a ⟶ b) :
    ComposableArrows.mk₁ (eqToHom h ≫ k) = ComposableArrows.mk₁ k := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- The edge at a vertex is that of the component. -/
theorem mk₁_componentEdge {H : X ⊗ Δ[1] ⟶ nerve FinPtd.{u}} {q₀ q₁ : X ⟶ nerve FinPtd.{u}}
    (h₀ : ι₀ ≫ H = q₀) (h₁ : ι₁ ≫ H = q₁) (x : X _⦋0⦌) :
    ComposableArrows.mk₁ (nerve.homEquiv (componentEdge H h₀ h₁ x)) =
      edgeAt H x :=
  ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans
    (component_eq_app_σ H x).symm

variable {T}

/-- Along a degenerate edge the map is the identity. -/
theorem mk₁_homEquiv_degenerate {x x' : X _⦋0⦌} (e : Edge x x') (f : X ⟶ nerve FinPtd.{u})
    {z : (nerve FinPtd.{u}) _⦋0⦌} (h : f.app _ e.edge = (nerve FinPtd.{u}).σ 0 z) :
    ComposableArrows.mk₁ (nerve.homEquiv (e.map f)) = ComposableArrows.mk₁ (𝟙 (nerveEquiv z)) :=
  ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans (h.trans
    ((congrArg ((nerve FinPtd.{u}).σ 0)
      (ComposableArrows.ext₀ rfl : z = ComposableArrows.mk₀ (nerveEquiv z))).trans
      (nerve.σ₀_mk₀_eq (nerveEquiv z))))

/-- The edge of the two ends of the chain over a vertex. -/
abbrev crossEdge (x : X _⦋0⦌) :
    Edge (X := ((Δ[1] : SSet.{u}) ⊗ X : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0, x)
      (stdSimplex.obj₀Equiv.symm 1, x) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), X.σ 0 x)
    (Prod.ext stdSimplex_δ_one_id (congrFun (congrArg (fun f : X _⦋0⦌ ⟶ X _⦋0⦌ => (f : _ → _))
      (SimplicialObject.δ_comp_σ_succ X (i := 0))) x))
    (Prod.ext stdSimplex_δ_zero_id (congrFun (congrArg (fun f : X _⦋0⦌ ⟶ X _⦋0⦌ => (f : _ → _))
      (SimplicialObject.δ_comp_σ_self X (i := 0))) x))

variable {H H' : ((Δ[1] : SSet.{u}) ⊗ X) ⊗ Δ[1] ⟶ nerve FinPtd.{u}} {c : X ⟶ nerve FinPtd.{u}}

/-- **The edges of a cylinder at the first end factor through the chain.** -/
theorem exists_factor (h₀ : ι₀ ≫ H = fst _ _ ≫ SSet.yonedaEquiv.symm T)
    (h₁ : ι₁ ≫ H = snd _ _ ≫ c) (x : X _⦋0⦌) :
    ∃ g : T.obj 1 ⟶ nerveEquiv (c.app _ x),
      edgeAt H (stdSimplex.obj₀Equiv.symm 1, x) = ComposableArrows.mk₁ g ∧
      edgeAt H (stdSimplex.obj₀Equiv.symm 0, x) = ComposableArrows.mk₁ (T.hom ≫ g) := by
  let e := crossEdge x
  have hn := homEquiv_map_comp_componentEdge H h₀ h₁ e
  have hT : ComposableArrows.mk₁ (nerve.homEquiv
      (e.map (fst _ _ ≫ SSet.yonedaEquiv.symm T))) = T :=
    ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans
      (yonedaEquiv_symm_app_id (X := nerve FinPtd.{u}) (n := 1) T)
  have hc : ComposableArrows.mk₁ (nerve.homEquiv (e.map (snd _ _ ≫ c))) =
      ComposableArrows.mk₁ (𝟙 (nerveEquiv (c.app _ x))) :=
    mk₁_homEquiv_degenerate e (snd _ _ ≫ c) (σ_naturality_apply c (n := 0) 0 x)
  let k := nerve.homEquiv (componentEdge H h₀ h₁
    (stdSimplex.obj₀Equiv.symm 1, x))
  have h₁' := (congrArg (fun e : ComposableArrows FinPtd.{u} 1 => e.obj 1) hT).symm
  refine ⟨eqToHom h₁' ≫ k, ?_, ?_⟩
  · exact (mk₁_componentEdge h₀ h₁ _).symm.trans (mk₁_eqToHom_comp h₁' k).symm
  · refine (mk₁_componentEdge h₀ h₁ _).symm.trans ?_
    refine Eq.trans ?_ (mk₁_comp_congr (hT.trans (ComposableArrows.mk₁_hom _).symm)
      (mk₁_eqToHom_comp h₁' k).symm)
    rw [hn]
    refine Eq.trans ?_ (mk₁_comp_congr rfl hc.symm)
    exact (congrArg ComposableArrows.mk₁ (Category.comp_id _)).symm

/-- **A cylinder under an epimorphism is determined at the first end.** -/
theorem ext [Epi T.hom] (h₀ : ι₀ ≫ H = fst _ _ ≫ SSet.yonedaEquiv.symm T)
    (h₁ : ι₁ ≫ H = snd _ _ ≫ c) (h₀' : ι₀ ≫ H' = fst _ _ ≫ SSet.yonedaEquiv.symm T)
    (h₁' : ι₁ ≫ H' = snd _ _ ≫ c)
    (h : ∀ x : X _⦋0⦌, edgeAt H (stdSimplex.obj₀Equiv.symm 0, x) =
      edgeAt H' (stdSimplex.obj₀Equiv.symm 0, x)) : H = H' := by
  refine cylinder_hom_ext (h₀.trans h₀'.symm) (h₁.trans h₁'.symm) fun z => ?_
  rw [← component_eq_app_σ, ← component_eq_app_σ]
  obtain ⟨i, x⟩ := z
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  obtain rfl | rfl : i = 0 ∨ i = 1 := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · exact h x
  · obtain ⟨g, hg, hg₀⟩ := exists_factor h₀ h₁ x
    obtain ⟨g', hg', hg₀'⟩ := exists_factor h₀' h₁' x
    obtain rfl : g = g' :=
      (cancel_epi T.hom).1 (mk₁_injective ((hg₀.symm.trans (h x)).trans hg₀'))
    exact hg.trans hg'.symm

/-- **A cylinder whose edges factor extends over the chain.** -/
theorem exists_cylinder [Epi T.hom] (K : ((Δ[0] : SSet.{u}) ⊗ X) ⊗ Δ[1] ⟶ nerve FinPtd.{u})
    (k₀ : ι₀ ≫ K = fst _ _ ≫ SSet.const (nerveEquiv.symm (T.obj 0)))
    (k₁ : ι₁ ≫ K = snd _ _ ≫ c)
    (hK : ∀ x : X _⦋0⦌, Factors T (edgeAt K (stdSimplex.obj₀Equiv.symm 0, x))) :
    ∃ V : ((Δ[1] : SSet.{u}) ⊗ X) ⊗ Δ[1] ⟶ nerve FinPtd.{u},
      ι₀ ≫ V = fst _ _ ≫ SSet.yonedaEquiv.symm T ∧ ι₁ ≫ V = snd _ _ ≫ c ∧
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ X ▷ Δ[1] ≫ V =
        K := by
  have hfac : ∀ x : X _⦋0⦌, ∃ g : T.obj 1 ⟶ nerveEquiv (c.app _ x),
      edgeAt K (stdSimplex.obj₀Equiv.symm 0, x) = ComposableArrows.mk₁ (T.hom ≫ g) := fun x => by
    obtain ⟨y, g, hg⟩ := hK x
    obtain rfl : y = nerveEquiv (c.app _ x) :=
      congrArg (fun e : ComposableArrows FinPtd.{u} 1 => e.obj 1)
        (hg.symm.trans (mk₁_componentEdge k₀ k₁ _).symm)
    exact ⟨g, hg⟩
  choose g hg using hfac
  have hnat : ∀ {x x' : X _⦋0⦌} (e : Edge x x'),
      g x ≫ nerve.homEquiv (e.map c) = g x' := fun {x x'} e => by
    let e' : Edge (X := ((Δ[0] : SSet.{u}) ⊗ X : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0, x)
        (stdSimplex.obj₀Equiv.symm 0, x') :=
      Edge.mk ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e.edge)
        (Prod.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)) e.src_eq)
        (Prod.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)) e.tgt_eq)
    have hn := homEquiv_map_comp_componentEdge K k₀ k₁ e'
    have h0 := mk₁_homEquiv_degenerate e' (fst _ _ ≫ SSet.const (nerveEquiv.symm (T.obj 0)))
      (z := nerveEquiv.symm (T.obj 0)) rfl
    refine (cancel_epi T.hom).1 (mk₁_injective ?_)
    rw [← Category.assoc]
    refine (mk₁_comp_congr ((hg x).symm.trans (mk₁_componentEdge k₀ k₁ _).symm)
      (g' := nerve.homEquiv (e'.map (snd _ _ ≫ c))) rfl).trans ?_
    rw [← hn]
    refine Eq.trans (mk₁_comp_congr h0 rfl) ?_
    refine (congrArg ComposableArrows.mk₁ (Category.id_comp _)).trans ?_
    exact (mk₁_componentEdge k₀ k₁ _).trans (hg x')
  let b := T.obj 1
  let P : X ⟶ nerve (Under b) :=
    nerveLift (fun x => Under.mk (g x))
      (fun e => Under.homMk (nerve.homEquiv (e.map c)) (hnat e))
      (fun x => Under.UnderMorphism.ext ((congrArg nerve.homEquiv (Edge.map_id x c)).trans
        (nerve.homEquiv_id _)))
      (fun h => Under.UnderMorphism.ext (nerve.homEquiv_comp (h.map c)))
  have hP : P ≫ nerveMap (Under.forget b) = c := by
    refine hom_ext_of_app_one fun e => ?_
    refine (congrArg ((nerveMap (Under.forget b)).app (op ⦋1⦌))
      (nerveLift_app_edge _ _ _ _ (Edge.mk' e))).trans ?_
    exact (nerveMap_app_mk₁ (Under.forget b) _).trans (mk₁_homEquiv_map c (Edge.mk' e))
  let α : CategoryTheory.Prod.fst (Fin 2) (Under b) ⋙ T ⟶
      CategoryTheory.Prod.snd (Fin 2) (Under b) ⋙ Under.forget b :=
    { app := fun o => T.map (homOfLE (Fin.le_last o.1) : o.1 ⟶ 1) ≫ o.2.hom
      naturality := fun o o' f => by
        dsimp
        rw [← Category.assoc, ← T.map_comp, Category.assoc, Under.w f.2]
        rfl }
  let Q : (Δ[1] : SSet.{u}) ⊗ X ⟶ nerve (Fin 2 × Under b) :=
    lift (snd _ _ ≫ P) (fst _ _) ≫ prismMap (Under b) 1
  let V : ((Δ[1] : SSet.{u}) ⊗ X) ⊗ Δ[1] ⟶ nerve FinPtd.{u} :=
    Q ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α
  have v₀ : ι₀ ≫ V = fst _ _ ≫ SSet.yonedaEquiv.symm T := by
    rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, Category.assoc]
    refine (congrArg (lift (snd _ _ ≫ P) (fst _ _) ≫ ·)
      (prismMap_comp_nerveMap_fst (Under b) T)).trans ?_
    exact lift_snd_assoc _ _ _
  have v₁ : ι₁ ≫ V = snd _ _ ≫ c := by
    rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, Category.assoc]
    refine (congrArg (fun f => lift (snd _ _ ≫ P) (fst _ _) ≫ f) ?_).trans
      ((lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hP)))
    exact (congrArg (prismMap (Under b) 1 ≫ ·) (rfl : _ =
      nerveMap (CategoryTheory.Prod.snd (Fin 2) (Under b)) ≫ nerveMap (Under.forget b))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (prismMap_comp_nerveMap_snd (Under b) 1)))
  refine ⟨V, v₀, v₁, cylinder_hom_ext ?_ ?_ fun z => ?_⟩
  · rw [ι₀_comp_assoc, v₀, k₀, whiskerRight_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) ?_
    rw [const_comp]
    exact congrArg SSet.const ((SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans
      (ComposableArrows.ext₀ rfl))
  · rw [ι₁_comp_assoc, v₁, k₁, whiskerRight_snd_assoc]
  · rw [← component_eq_app_σ, ← component_eq_app_σ]
    obtain ⟨o, x⟩ := z
    obtain rfl : o = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hz : (Q.app _ ((stdSimplex.obj₀Equiv.symm 0, x) :
        ((Δ[1] : SSet.{u}) ⊗ X) _⦋0⦌) : (nerve (Fin 2 × Under b)) _⦋0⦌) =
          nerveEquiv.symm ((0 : Fin 2), Under.mk (g x)) :=
      (congrArg (fun a => (prismMap (Under b) 1).app _ (a, stdSimplex.obj₀Equiv.symm 0))
        (show P.app _ x = nerveEquiv.symm (Under.mk (g x)) from
          nerveLift_app_zero _ _ _ _ x)).trans (ComposableArrows.ext₀ rfl)
    refine Eq.trans ?_ ((hg x).symm)
    refine Eq.trans (?_ : _ = edgeAt (InfinityCat.nerveHomotopy α)
      (Q.app _ ((stdSimplex.obj₀Equiv.symm 0, x) : ((Δ[1] : SSet.{u}) ⊗ X) _⦋0⦌))) ?_
    · refine congrArg SSet.yonedaEquiv ?_
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp only [Category.assoc, whiskerRight_fst, whiskerRight_fst_assoc, lift_fst,
          lift_fst_assoc]
        exact (const_comp _ _).trans rfl
      · simp
    · rw [hz]
      exact (InfinityCat.component_nerveHomotopy α ((0 : Fin 2), Under.mk (g x))).trans rfl

end FieldTheoryResults.DefectTriple.InertCylinders

end
