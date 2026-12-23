import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.InvertingColimits
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Pack
import Canon.Bridge.Proofs.InfinityCat.Directions.BarTransfer
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.GoodUnderlying
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation

/-!
# Bar colimits of sections

If every value of a diagram of lines has bar colimits and the maps between the values preserve
those of algebras, the line of sections inverting a set of edges has bar colimits.

## Main results

* `Canon.NerveSection.hasBarColimits_sectionDiagram`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.NerveSection

open MultiSimplex

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {E : Set (X _⦋1⦌)}
  {D : (MultiSimplex 1)ᵒᵖ ⥤ I ⥤ SSet.{u}}

/-- Evaluation of a line of sections at a vertex. -/
def evalLine (x : X _⦋0⦌) : sectionDiagram p E D ⟶ D.flip.obj (chain p x).right where
  app b := (invertingPart p (D.obj b) E).ι ≫ evalSpace x
  naturality b b' f := by
    show (invertingMap E (D.map f) ≫ (invertingPart p (D.obj b') E).ι) ≫ evalSpace x =
      ((invertingPart p (D.obj b) E).ι ≫ evalSpace x) ≫ (D.map f).app _
    rw [Category.assoc _ (evalSpace x), ← pushSpace_evalSpace]
    rfl

/-- The line of sections inverting a set of edges has bar colimits, if every value has and the maps
between the values preserve those of algebras. -/
theorem hasBarColimits_sectionDiagram (hD : ∀ b c, SSet.Quasicategory ((D.obj b).obj c))
    (hbar : ∀ c, HasBarColimits (D.flip.obj c))
    (hpres : ∀ {c c' : I} (h : c ⟶ c') (s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙
      Over.forget two : CellularOver two ⥤ MultiSimplex 1).op) (D.flip.obj c)),
        s.PreservesCocartesian (MultiSimplex.inert 1) →
          SSet.PreservesColimitOf ((D.obj (op (one 1))).map h) (barDiagram s)) :
    HasBarColimits (sectionDiagram p E D) := by
  intro s hs
  let ι₁' := (invertingPart p (D.obj (op (one 1))) E).ι
  have halg : ∀ {c : I} (ψ : sectionDiagram p E D ⟶ D.flip.obj c),
      (s.push ψ).PreservesCocartesian (MultiSimplex.inert 1) := fun ψ e h he ↦
    SSet.isEquivalenceEdge_mk'_app (hs e h he) _
  have hd : HasPointwiseColimits (barDiagram s ≫ ι₁') := fun v ↦ by
    obtain ⟨⟨η, hη⟩, -⟩ := hbar _ _ (halg (evalLine v))
    obtain ⟨H, hH⟩ := SSet.coconeSpace_o.exists_ofHomotopy_eq η
    rw [← hH] at hη
    refine ⟨H.h, _, H.h₀.trans ((barDiagram_push s (evalLine v)).trans
      (Category.assoc _ _ _).symm), H.h₁, fun c h ↦ ?_⟩
    exact hpres h _ (halg (evalLine v)) H.h _ H.h₀ ((SSet.isColimitCylinder_iff H).2 hη)
  refine ⟨?_, fun a a' hne d w θ hcore ⟨e, he⟩ hcol ↦ ?_⟩
  · obtain ⟨k, z, hk₀, -, hk, -⟩ := exists_isPointwiseColimit (hD _) hd
    obtain ⟨H, -, hH⟩ := hk.exists_homotopy
    exact hk₀ ▸ ⟨_, hH⟩
  let F := sectionDiagram p E D
  have : ∀ c, SSet.Quasicategory ((D.obj (op (one 1))).obj c) := hD _
  have hcell : SSet.IsColimitCylinder (θ.h ≫ F.map (MultiSimplex.cellMap a').op)
      ((F.map (MultiSimplex.cellMap a').op).app _ w) :=
    (SSet.isColimitCylinder_comp_iff θ _).2 hcol
  have hd₁ : HasPointwiseColimits
      ((SSet.ι₀ ≫ θ.h ≫ F.map (MultiSimplex.cellMap a').op) ≫ ι₁') := by
    rw [θ.h₀_assoc]
    exact hd.of_areEquivalentMaps (hD _)
      ((SSet.AreEquivalentMaps.of_homotopy e he).postcomp ι₁').symm
  have hpt := IsPointwiseColimit.of_isColimitCylinder (hD _) hd₁ hcell
  have key : ∀ (v : X _⦋0⦌) (c : I) (h : (chain p v).right ⟶ c),
      SSet.IsColimitCylinder (((θ.h ≫ F.map longEdge.op) ≫ ι₁') ≫ evalSpace v ≫
          (D.obj (op (one 1))).map h)
        ((evalSpace v ≫ (D.obj (op (one 1))).map h).app _
          (ι₁'.app _ ((F.map longEdge.op).app _ w))) := fun v c h ↦ by
    let ψ : F ⟶ D.flip.obj c := evalLine v ≫ D.flip.map h
    let G := D.flip.obj c
    let θ' : SSet.Homotopy (d ≫ ψ.app _) (SSet.const ((ψ.app (op two)).app _ w)) :=
      SSet.Homotopy.ofCylinder (θ.h ≫ ψ.app _) (θ.h₀_assoc _)
        (by rw [θ.h₁_assoc, SSet.const_comp])
    have nat : ∀ g : (op two : (MultiSimplex 1)ᵒᵖ) ⟶ op (one 1),
        (θ.h ≫ F.map g) ≫ ψ.app _ = θ'.h ≫ G.map g := fun g ↦ by
      show _ = (θ.h ≫ ψ.app _) ≫ G.map g
      simp only [Category.assoc]
      exact congrArg (θ.h ≫ ·) (ψ.naturality g)
    have natw : ∀ g : (op two : (MultiSimplex 1)ᵒᵖ) ⟶ op (one 1),
        (ψ.app _).app _ ((F.map g).app _ w) = (G.map g).app _ ((ψ.app (op two)).app _ w) :=
      fun g ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality g) (op ⦋0⦌)) w
    have hψ : ψ.app (op (one 1)) = ι₁' ≫ evalSpace v ≫ (D.obj (op (one 1))).map h :=
      Category.assoc _ _ _
    refine Eq.mp (congrArg (fun q ↦ SSet.IsColimitCylinder q _) (Category.assoc _ _ _).symm) ?_
    refine Eq.mp (congrArg (fun q ↦ SSet.IsColimitCylinder ((θ.h ≫ F.map longEdge.op) ≫ q)
      (q.app _ ((F.map longEdge.op).app _ w))) hψ) ?_
    rw [nat, natw]
    have : SSet.Quasicategory (G.obj (op (one 1))) := hD _ c
    refine (SSet.isColimitCylinder_comp_iff θ' _).2 ((hbar c _ (halg ψ)).2 a a' hne _ _ θ' ?_ ?_
      ((SSet.isColimitCylinder_comp_iff θ' _).1 ?_))
    · rw [← nat]
      exact SymmetricMonoidalQuasicategory.range_comp_le_core hcore _
    · have := (SSet.AreEquivalentMaps.of_homotopy e he).postcomp (ψ.app _)
      rw [Category.assoc, show F.map (MultiSimplex.cellMap a').op ≫ ψ.app _ =
          ψ.app _ ≫ G.map (MultiSimplex.cellMap a').op
        from ψ.naturality _, ← Category.assoc, ← barDiagram_push] at this
      exact this.exists_homotopy
    · rw [← nat, ← natw, hψ]
      exact hpt v c h
  have hk₁ : SSet.ι₁ ≫ θ.h ≫ F.map longEdge.op =
      SSet.const ((F.map longEdge.op).app _ w) := by
    rw [θ.h₁_assoc, SSet.const_comp]
  refine (SSet.isColimitCylinder_comp_iff θ _).1
    (isColimitCylinder_invertingPart (hD _) (fun v ↦ ?_) hk₁ fun v c h ↦ ?_)
  · exact ⟨((θ.h ≫ F.map longEdge.op) ≫ ι₁') ≫ evalSpace v,
      (evalSpace v).app _ (ι₁'.app _ ((F.map longEdge.op).app _ w)),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalSpace v) (Category.assoc _ _ _).symm),
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalSpace v)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι₁') hk₁).trans
          (SSet.const_comp _ _))))).trans (SSet.const_comp _ _),
      fun c h ↦ by rw [Category.assoc]; exact key v c h⟩
  · exact key v c h

end Canon.NerveSection
