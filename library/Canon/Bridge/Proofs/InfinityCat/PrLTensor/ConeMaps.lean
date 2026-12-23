import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ExtensionLift
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.OperatorArrows
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransport
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.ConeFaces

/-!
# Maps between cones of presentable infinity-categories

Two cones in the operad of presentable infinity-categories with the same diagram and the same
image in pointed finite sets, the apices over `{*, 1}`, and a map between their cones of
infinity-categories whose functor at the apices preserves small colimits give a map between the
cones themselves: the missing simplices extend from the products by operators.

## Main results

* `InfinityCat.PrLTensor.exists_map_of_cones`: the map between the cones.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace NerveCone

variable {K : Type (u + 1)} [Category.{0} K]

/-- The join with the interval collapsed onto one cone. -/
abbrev collapseInterval : nerve (Join K (Fin 2)) ⟶ nerve (Join K (Fin 1)) :=
  nerveMap (mapVertices K (⟨fun _ => 0, monotone_const⟩ : Fin 2 →o Fin 1))

/-- Both cones of the collapsed join are the cone. -/
theorem endCone_collapseInterval (j : Fin 2) :
    endCone (K := K) j ≫ collapseInterval = 𝟙 (nerve (Join K (Fin 1))) := by
  refine (mapVertices_comp _ _).trans ?_
  refine Eq.trans (congrArg nerveMap (CategoryTheory.Functor.hext (G := 𝟭 (Join K (Fin 1)))
    (fun z => ?_) fun a b h => ?_)) rfl
  · rcases z with a | b
    · rfl
    · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · cases h with
    | left => rfl
    | right b c g =>
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    | edge c d =>
      obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl

private theorem eq_or_eq_of_ne : ∀ i a b : Fin 2, a ≠ b → i = a ∨ i = b := by decide

private theorem apply_eq_self_of_surjective (t : Fin 2 →o Fin 2) (ht : ∀ l, ∃ i, t i = l)
    (i : Fin 2) : t i = i := by
  have h01 : t 0 ≤ t 1 := t.monotone (Fin.zero_le 1)
  obtain ⟨a, ha⟩ := ht 0
  obtain ⟨b, hb⟩ := ht 1
  revert ha hb h01
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp <;> omega

/-- An edge of the join with the interval outside the rim is the edge of the interval. -/
theorem eq_rightSimplex_of_not_mem_rim (s : (nerve (Join K (Fin 2))) _⦋1⦌)
    (hs : s ∉ (rim K 1).obj (op ⦋1⦌)) : s = SSet.yonedaEquiv (rightSimplex K 1) := by
  let x : ComposableArrows (Join K (Fin 2)) 1 := s
  have h : ∀ l : Fin 2, ∃ i, x.obj i = .right l := fun l => by
    by_contra hl
    exact hs ⟨l, fun i hi => hl ⟨i, hi⟩⟩
  have hall : ∀ i, ∃ l, x.obj i = .right l := fun i => by
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    rcases eq_or_eq_of_ne i a b fun e => absurd (ha.symm.trans (e ▸ hb))
      fun e' => absurd (Join.right.inj e') (by decide) with rfl | rfl
    · exact ⟨0, ha⟩
    · exact ⟨1, hb⟩
  obtain ⟨t, rfl⟩ := exists_rightSimplex_eq x hall
  refine congrArg ((rightSimplex K 1).app (op ⦋1⦌))
    (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_))))
  have hmem : ∀ l, ∃ i, stdSimplex.asOrderHom t i = l := fun l =>
    (h l).imp fun _ hi => Join.right.inj hi
  exact apply_eq_self_of_surjective (stdSimplex.asOrderHom t) hmem i

end NerveCone

namespace PrLTensor

open NerveCone PresentableFamily

variable {K : Type (u + 1)} [Category.{0} K]

/-- A functor between products of one member that preserves small colimits is an operator. -/
theorem exists_operator_of_single {X Y : PresentableFamily.{w, u}} (hX : X.1 = 1) (hY : Y.1 = 1)
    {φ : (CatFamily.productObj (toCatFamily X)).carrier ⟶
      (CatFamily.productObj (toCatFamily Y)).carrier}
    (hφ : SSet.PreservesSmallColimits.{w} φ) :
    ∃ o : toCatFamily X ⟶ toCatFamily Y, IsMultilinear.{w} o ∧
      AreNaturallyEquivalent φ (CatFamily.productHom o) ∧
      (ComposableArrows.mk₁ (show FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 from CatFamily.index o) :
        ComposableArrows FinPtd.{u + 1} 1) = NFin.{u + 1}.σ 0 (NFin.pt 1) := by
  obtain ⟨n, C⟩ := X
  obtain ⟨m, D⟩ := Y
  obtain rfl : n = 1 := hX
  obtain rfl : m = 1 := hY
  refine exists_operator_of_projections (X := ⟨1, C⟩) (Y := ⟨1, D⟩) rfl rfl fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  let X' : CatFamily.{u} := toCatFamily ⟨1, C⟩
  let Y' : CatFamily.{u} := toCatFamily ⟨1, D⟩
  let δ : X'.member (0 : Fin 1) ⟶ piSSet X'.member := piSSetLift fun j =>
    eqToHom (congrArg X'.member (Subsingleton.elim (α := Fin 1) (0 : Fin 1) j))
  have h₁ : piSSetProj (X := X'.member) (0 : Fin 1) ≫ δ = 𝟙 _ := piSSet_hom_ext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have h₂ : δ ≫ piSSetProj (X := X'.member) (0 : Fin 1) = 𝟙 _ := piSSetLift_proj _ _
  have hδ : IsIso δ := ⟨piSSetProj (0 : Fin 1), h₂, h₁⟩
  have hπ : IsIso (piSSetProj (X := Y'.member) (0 : Fin 1)) :=
    ⟨piSSetLift fun j => eqToHom (congrArg Y'.member
        (Subsingleton.elim (α := Fin 1) (0 : Fin 1) j)),
      piSSet_hom_ext fun j => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl, piSSetLift_proj _ _⟩
  have : Quasicategory (piSSet X'.member) := (CatFamily.productObj X').toQCat.property
  have : Quasicategory (piSSet Y'.member) := (CatFamily.productObj Y').toQCat.property
  refine ⟨δ ≫ φ ≫ piSSetProj (X := Y'.member) (0 : Fin 1), ?_, ?_⟩
  · exact PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso δ).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hφ
        (isEquivalence_of_isIso (piSSetProj (X := Y'.member) (0 : Fin 1))).preservesSmallColimits)
  · exact (congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ ≫ piSSetProj (X := Y'.member) (0 : Fin 1)) h₁).trans
        (Category.id_comp _))).symm).mp (areNaturallyEquivalent_refl _)

/-- **A map between the cones of infinity-categories that preserves small colimits at the apices
gives a map between the cones of presentable infinity-categories.** -/
theorem exists_map_of_cones (C₀ C₁ : nerve (Join K (Fin 1)) ⟶ PrLTensor.{w, u})
    (hleft : nerveMap (Join.inclLeft K (Fin 1)) ≫ C₀ = nerveMap (Join.inclLeft K (Fin 1)) ≫ C₁)
    (hproj : C₁ ≫ proj = C₀ ≫ proj)
    (hpt : (C₀ ≫ proj).app _ (rightVertex K 0 0) = NFin.pt.{u + 1} 1)
    (G : nerve (Join K (Fin 2)) ⟶ CatInfty.{u}) (h₀ : endCone 0 ≫ G = C₀ ≫ toCatInfty)
    (h₁ : endCone 1 ≫ G = C₁ ≫ toCatInfty)
    (φ : CatFamily.productObj (toCatFamily (vertexFamily (C₀.app _ (rightVertex K 0 0)))) ⟶
      CatFamily.productObj (toCatFamily (vertexFamily (C₁.app _ (rightVertex K 0 0)))))
    (hφ : Straightening.arrowOfEdge (C := CatObj.{u})
      (SSet.yonedaEquiv (rightSimplex K 1 ≫ G)) = Arrow.mk φ)
    (hφc : SSet.PreservesSmallColimits.{w} (X := (CatFamily.productObj _).carrier)
      (Y := (CatFamily.productObj _).carrier) φ) :
    ∃ P : nerve (Join K (Fin 2)) ⟶ PrLTensor.{w, u}, endCone 0 ≫ P = C₀ ∧
      endCone 1 ≫ P = C₁ ∧ P ≫ proj = collapseInterval ≫ C₀ ≫ proj := by
  obtain ⟨f, hf⟩ := exists_rim_one C₀ C₁ hleft
  let ν : nerve (Join K (Fin 2)) ⟶ NFin.{u + 1} := collapseInterval ≫ C₀ ≫ proj
  have hνj : ∀ j : Fin 2, endCone j ≫ ν = C₀ ≫ proj := fun j => by
    rw [← Category.assoc, endCone_collapseInterval, Category.id_comp]
  have hmem : ∀ j d (y : (nerve (Join K (Fin 1))).obj d),
      (endCone j).app d y ∈ (rim K 1).obj d := fun j d y => endCone_mem_rim j y
  have hend : ∀ (j : Fin 2) d (y : (nerve (Join K (Fin 1))).obj d),
      f.app d ⟨(endCone j).app d y, hmem j d y⟩ = (![C₀, C₁] j).app d y := fun j d y =>
    hf j d y (hmem j d y)
  have hG : (rim K 1).ι ≫ G = f ≫ inclusion ≫ CatInftyTimes.product :=
    rim_one_ext fun j d y hy => by
      refine Eq.trans ?_ (congrArg ((inclusion ≫ CatInftyTimes.product).app d) (hend j d y)).symm
      match j with
      | 0 => exact congrArg (fun ψ => ψ.app d y) h₀
      | 1 => exact congrArg (fun ψ => ψ.app d y) h₁
  have hν : (rim K 1).ι ≫ ν = f ≫ proj := rim_one_ext fun j d y hy => by
    refine Eq.trans ?_ (congrArg (proj.app d) (hend j d y)).symm
    refine (congrArg (fun ψ => ψ.app d y) (hνj j)).trans ?_
    match j with
    | 0 => rfl
    | 1 => exact (congrArg (fun ψ => ψ.app d y) hproj).symm
  obtain ⟨P, hP, hPν⟩ := exists_extension (rim K 1) (fun k => vertex_mem_rim k) f G ν hG hν
    (fun {k l} e => (em (e.edge ∈ (rim K 1).obj (op ⦋1⦌))).imp id fun he X Y hX hY => by
      have hs := eq_rightSimplex_of_not_mem_rim e.edge he
      have hk : k = (endCone 0).app _ (rightVertex K 0 0) := e.src_eq.symm.trans
        ((congrArg ((nerve (Join K (Fin 2))).δ 1) hs).trans (ComposableArrows.ext₀ rfl))
      have hl : l = (endCone 1).app _ (rightVertex K 0 0) := e.tgt_eq.symm.trans
        ((congrArg ((nerve (Join K (Fin 2))).δ 0) hs).trans (ComposableArrows.ext₀ rfl))
      subst hk hl
      have hx : C₀.app _ (rightVertex K 0 0) = object X.2 := (hend 0 _ _).symm.trans hX
      have hy : C₁.app _ (rightVertex K 0 0) = object Y.2 := (hend 1 _ _).symm.trans hY
      obtain rfl : vertexFamily (C₀.app _ (rightVertex K 0 0)) = X := congrArg vertexFamily hx
      obtain rfl : vertexFamily (C₁.app _ (rightVertex K 0 0)) = Y := congrArg vertexFamily hy
      have hcard : ∀ C : nerve (Join K (Fin 1)) ⟶ PrLTensor.{w, u},
          C ≫ proj = C₀ ≫ proj → ∀ Z : PresentableFamily.{w, u},
            C.app _ (rightVertex K 0 0) = object Z.2 → Z.1 = 1 := fun C hC Z hZ =>
        congrArg (fun z : ComposableArrows FinPtd.{u + 1} 0 => (z.obj 0).card)
          (((congrArg (proj.app _) hZ).symm.trans
            (congrArg (fun ψ => ψ.app _ (rightVertex K 0 0)) hC)).trans hpt)
      obtain ⟨o, ho, hφo, hoi⟩ :=
        exists_operator_of_single (hcard C₀ rfl _ hx) (hcard C₁ hproj _ hy) hφc
      refine ⟨φ, o, ho, ?_, ?_, hφo⟩
      · exact ((congrArg (fun z => Straightening.arrowOfEdge (C := CatObj.{u}) (G.app (op ⦋1⦌) z))
          hs).trans (congrArg (Straightening.arrowOfEdge (C := CatObj.{u}))
            (SSet.yonedaEquiv_comp _ _).symm)).trans hφ
      · refine Eq.trans ?_ hoi.symm
        rw [hs, ← SSet.yonedaEquiv_comp]
        refine Eq.trans ?_ (congrArg ((NFin.{u + 1}).σ 0) hpt)
        refine (SSet.yonedaEquiv_comp _ _).trans ?_
        refine Eq.trans ?_ (SSet.σ_naturality_apply (C₀ ≫ proj) 0 (rightVertex K 0 0))
        refine congrArg ((C₀ ≫ proj).app _) ?_
        exact ComposableArrows.ext₁ rfl rfl (ULift.down_injective (Subsingleton.elim _ _)))
  refine ⟨P, ?_, ?_, hPν⟩
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y =>
      (congrArg (fun ψ => ψ.app d ⟨_, hmem 0 d y⟩) hP).trans (hend 0 d y)
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y =>
      (congrArg (fun ψ => ψ.app d ⟨_, hmem 1 d y⟩) hP).trans (hend 1 d y)

end PrLTensor

end InfinityCat
