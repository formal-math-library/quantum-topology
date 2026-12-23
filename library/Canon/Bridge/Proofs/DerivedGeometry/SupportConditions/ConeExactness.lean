import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ConeLevelPoints
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedLegs
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ConeIndex
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SectionMapDegenerate
import Canon.Lemmas.RingTheory.Flat.SemisimplicialBaseChange

/-!
# Descent of maps along a cone of smooth points

Let a cone of smooth points on a category with objects `b n`, cofaces and a first vertex have a
faithfully flat first leg and pushouts of homology rings in degree zero.  For two coCartesian
sections over the cone, the first supported at the apex, the maps between the values over the base
are the base changes of those at the apex, so their alternating complex resolves these.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `DerivedGeometry.Prestack.zeroHomologyMap_of_compStruct`: composites of edges.
* `DerivedGeometry.Prestack.exact_sectionMap_of_cone`: the descent.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.NerveEdge (hom)
open DerivedGeometry.SupportConditions (sectionMap sectionHom)

noncomputable section

namespace DerivedGeometry.Prestack

section Edges

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **The map of homology in degree zero of a composite of edges.** -/
theorem zeroHomologyMap_of_compStruct {a b c : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    {e₁ : Edge a b} {e₂ : Edge b c} {e₃ : Edge a c} (t : Edge.CompStruct e₁ e₂ e₃)
    {φ₁ : (algebraOf ((smoothPoints.algebra Y).app _ a)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ b)).1}
    {φ₂ : (algebraOf ((smoothPoints.algebra Y).app _ b)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ c)).1}
    {φ₃ : (algebraOf ((smoothPoints.algebra Y).app _ a)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ c)).1}
    (h₁ : (algebraEdge φ₁).edge = (smoothPoints.algebra Y).app _ e₁.edge)
    (h₂ : (algebraEdge φ₂).edge = (smoothPoints.algebra Y).app _ e₂.edge)
    (h₃ : (algebraEdge φ₃).edge = (smoothPoints.algebra Y).app _ e₃.edge)
    (x : CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ a)).1) :
    CommDGAlgCat.zeroHomologyMap φ₃ x =
      CommDGAlgCat.zeroHomologyMap φ₂ (CommDGAlgCat.zeroHomologyMap φ₁ x) := by
  have h : CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₃) =
      CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₁) ≫
        CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₂) := by
    refine (cancel_epi (componentsIso a).hom).1 ?_
    rw [← componentsIso_natural e₃ φ₃ h₃, ← Category.assoc, ← componentsIso_natural e₁ φ₁ h₁,
      Category.assoc, ← componentsIso_natural e₂ φ₂ h₂, ← Category.assoc]
    exact congrArg (· ≫ _) (InfinityCat.NerveEdge.hom_comp
      ((t.map (smoothPoint Y)).map (Y.proj ≫ animatedAlgebras.piZero k))).symm
  exact ConcreteCategory.congr_hom h x

/-- An edge after a degenerate one has the map of the edge. -/
theorem zeroHomologyMap_of_compStruct_degenerate {a b c : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    {e₁ : Edge a b} {e₂ : Edge b c} {e₃ : Edge a c} (t : Edge.CompStruct e₁ e₂ e₃)
    (h₀ : e₁.edge = (smoothPoints Y : SSet.{u + 1}).σ 0 a) (f : Edge a c)
    (hf : f.edge = e₂.edge)
    {φ₃ ψ : (algebraOf ((smoothPoints.algebra Y).app _ a)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ c)).1}
    (h₃ : (algebraEdge φ₃).edge = (smoothPoints.algebra Y).app _ e₃.edge)
    (hψ : (algebraEdge ψ).edge = (smoothPoints.algebra Y).app _ f.edge) :
    CommDGAlgCat.zeroHomologyMap φ₃ = CommDGAlgCat.zeroHomologyMap ψ := by
  obtain rfl : b = a := e₁.tgt_eq.symm.trans ((congrArg _ h₀).trans
    (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a))
  obtain rfl : f = e₂ := Edge.ext hf
  obtain rfl : e₁ = Edge.id b := Edge.ext (h₀.trans (Edge.id_edge b).symm)
  have h : CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₃) =
      CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ) := by
    refine (cancel_epi (componentsIso b).hom).1 ?_
    rw [← componentsIso_natural e₃ φ₃ h₃, ← componentsIso_natural f ψ hψ]
    refine congrArg (· ≫ _) ((InfinityCat.NerveEdge.hom_comp
      ((t.map (smoothPoint Y)).map (Y.proj ≫ animatedAlgebras.piZero k))).symm.trans ?_)
    rw [Edge.map_id, Edge.map_id, InfinityCat.NerveEdge.hom_id, Category.id_comp]
  exact congrArg (fun g => CommAlgCat.Hom.hom g) h

end Edges

open InfinityCat.ConeIndex (start finish startHom base leg toCone)

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})] [InnerFibration q]
  {B : Type (u + 1)} [Category.{0} B]
  {c : cylinderCone (nerve B : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1})}

omit [CharZero k] [InnerFibration q] [Quasicategory (smoothPoints Y : SSet.{u + 1})] in
/-- All legs between two objects have one map of homology in degree zero. -/
theorem zeroHomologyMap_leg_eq [Algebra ℚ k] {a b : B} (θ θ' : a ⟶ b)
    {φ φ' : (levelAlgebra (toCone B ≫ c) (start a)).1 ⟶
      (levelAlgebra (toCone B ≫ c) (finish b)).1}
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _
      ((toCone B ≫ c).app _ (nerve.edgeMk (leg θ)).edge))
    (hφ' : (algebraEdge φ').edge = (smoothPoints.algebra Y).app _
      ((toCone B ≫ c).app _ (nerve.edgeMk (leg θ')).edge)) :
    CommDGAlgCat.zeroHomologyMap φ = CommDGAlgCat.zeroHomologyMap φ' := by
  let j := toCone B ≫ c
  have h₀ : ∀ θ : a ⟶ b, j.app (op ⦋1⦌) (nerve.edgeMk (startHom θ)).edge =
      (smoothPoints Y : SSet.{u + 1}).σ 0 (j.app (op ⦋0⦌) (nerveEquiv.symm (start a))) := fun θ =>
    (congrArg (c.app (op ⦋1⦌)) (ConeIndex.toCone_startHom θ)).trans
      (σ_naturality_apply c 0 _)
  have hv : j.app (op ⦋0⦌) (nerveEquiv.symm (start a)) =
      j.app (op ⦋0⦌) (nerveEquiv.symm (start b)) :=
    ((congrArg _ (h₀ θ)).trans (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)).symm.trans
      ((nerve.edgeMk (startHom θ)).map j).tgt_eq
  let f := ((nerve.edgeMk (leg (𝟙 b))).map j).ofEq hv.symm rfl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (levelAlgebra j (start a)).1 ⟶ (levelAlgebra j (finish b)).1,
      (algebraEdge ψ).edge = (smoothPoints.algebra Y).app _ f.edge := by
    obtain ⟨ψ, hψ⟩ := exists_algebraEdge_eq ((f.map (smoothPoints.algebra Y)).ofEq
      (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
    exact ⟨ψ, hψ⟩
  have key : ∀ (θ : a ⟶ b) {χ : (levelAlgebra j (start a)).1 ⟶ (levelAlgebra j (finish b)).1},
      (algebraEdge χ).edge = (smoothPoints.algebra Y).app _
        (j.app _ (nerve.edgeMk (leg θ)).edge) →
      CommDGAlgCat.zeroHomologyMap χ = CommDGAlgCat.zeroHomologyMap ψ := fun θ χ hχ =>
    zeroHomologyMap_of_compStruct_degenerate
      (e₁ := (nerve.edgeMk (startHom θ)).map j) (e₂ := (nerve.edgeMk (leg (𝟙 b))).map j)
      (e₃ := (nerve.edgeMk (leg θ)).map j)
      ((((nerve.nonempty_compStruct_iff _ _ _).2 (ConeIndex.startHom_comp_leg θ)).some).map j)
      (h₀ θ) f rfl hχ hψ
  exact (key θ hφ).trans (key θ' hφ').symm

variable {X F : cylinderCone (nerve B : SSet.{u + 1}) ⟶ Z} (hX : X ≫ q = c) (hF : F ≫ q = c)
  (hXc : ∀ e, IsCoCartesianEdge q (X.app (op ⦋1⦌) e))
  (hFc : ∀ e, IsCoCartesianEdge q (F.app (op ⦋1⦌) e))

include hX hF in
omit [CharZero k] [Quasicategory (smoothPoints Y : SSet.{u + 1})] in
/-- The maps completing squares along parallel legs are equal. -/
theorem sectionMap_leg_eq {a b : B} (θ θ' : a ⟶ b)
    (g : nerveSectionObj (toCone B ≫ X) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hX))
        (start a) ⟶
      nerveSectionObj (toCone B ≫ F) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF))
        (start a)) :
    sectionMap (σx := toCone B ≫ X) (σF := toCone B ≫ F)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hX))
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF)) (fun _ => hXc _) (leg θ) g =
      sectionMap (σx := toCone B ≫ X) (σF := toCone B ≫ F)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hX))
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF)) (fun _ => hXc _) (leg θ') g := by
  have hdeg : ∀ {E : SSet.{u + 1}} (G : cylinderCone (nerve B : SSet.{u + 1}) ⟶ E)
      (l : start a ⟶ start b), (toCone B ≫ G).app (op ⦋1⦌) (nerve.edgeMk l).edge =
        E.σ 0 ((toCone B ≫ G).app (op ⦋0⦌) (nerveEquiv.symm (start a))) := fun {E} G l => by
    have hl : l = startHom l.1 := Prod.ext rfl (Subsingleton.elim _ _)
    rw [hl]
    exact (congrArg (G.app (op ⦋1⦌)) (ConeIndex.toCone_startHom _)).trans
      (σ_naturality_apply G 0 _)
  let hσx : (toCone B ≫ X) ≫ q = toCone B ≫ c :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hX)
  let hσF : (toCone B ≫ F) ≫ q = toCone B ≫ c :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF)
  have key : ∀ θ : a ⟶ b, sectionMap hσx hσF (fun _ => hXc _) (leg θ) g =
      sectionMap hσx hσF (fun _ => hXc _) (leg (𝟙 b))
        (sectionMap hσx hσF (fun _ => hXc _) (startHom θ) g) := fun θ =>
    (congrArg (fun l => sectionMap hσx hσF (fun _ => hXc _) l g)
      (ConeIndex.startHom_comp_leg θ)).symm.trans
        (SupportConditions.sectionMap_comp hσx hσF (fun _ => hXc _) _ _ g)
  refine (key θ).trans ((congrArg _ ?_).trans (key θ').symm)
  exact SupportConditions.sectionMap_eq_of_degenerate _ _ _ _ _ (hdeg c) (hdeg X) (hdeg F) g

variable (b : ℕ → B) (v : ∀ n, b 0 ⟶ b n)
  (coface : ∀ n, Fin (n + 2) → (b n ⟶ b (n + 1)))
  (hδ : ∀ n (i : Fin (n + 2)), coface n 0 ≫ coface (n + 1) i.succ = coface n i ≫ coface (n + 1) 0)
  (hv : ∀ n (i : Fin (n + 2)), v (n + 1) ≫ coface (n + 1) i.succ = v (n + 2))
  (hv₁ : coface 0 1 = v 1) (hne : ∀ a : B, Nonempty (b 0 ⟶ a))

include hN hfin hrel hXc hFc hδ hv hv₁ hne in
/-- **Maps descend along the cone**: the complex of maps over the base resolves those at the
apex. -/
theorem exact_sectionMap_of_cone
    (hpush : ∀ n (φ₁ : (levelAlgebra (toCone B ≫ c) (start (b 0))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (b 0))).1)
      (φ₂ : (levelAlgebra (toCone B ≫ c) (start (b 0))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (b n))).1)
      (ψ₁ : (levelAlgebra (toCone B ≫ c) (finish (b 0))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (b (n + 1)))).1)
      (ψ₂ : (levelAlgebra (toCone B ≫ c) (finish (b n))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (b (n + 1)))).1),
      (algebraEdge φ₁).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (leg (𝟙 (b 0)))).edge) →
      (algebraEdge φ₂).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (leg (v n))).edge) →
      (algebraEdge ψ₁).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (base (v (n + 1)))).edge) →
      (algebraEdge ψ₂).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (base (coface n 0))).edge) →
      IsPushout (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₁))
        (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₂))
        (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ₁))
        (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ₂)))
    (hff : ∀ φ : (levelAlgebra (toCone B ≫ c) (start (b 0))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (b 0))).1,
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (leg (𝟙 (b 0)))).edge) →
      (CommDGAlgCat.zeroHomologyMap φ).toRingHom.FaithfullyFlat)
    (hx : ∃ x, Nonempty (nerveSectionObj (toCone B ≫ X)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hX)) (start (b 0)) ≅
      HomotopyCategory.mk ((InfinityCat.fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) x))) :
    letI : ∀ d : ConeIndex B, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        ((toCone B ≫ c).app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    let τ := fun {d d' : ConeIndex B} (l : d ⟶ d') => sectionMap (σx := toCone B ≫ X)
      (σF := toCone B ≫ F) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hX))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF)) (fun _ => hXc _) l
    (∀ n z, ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • τ (base (coface (n + 1) i)) z = 0 →
        ∃ w, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • τ (base (coface n i)) w = z) ∧
      Function.Injective (τ (leg (𝟙 (b 0)))) ∧
      ∀ z, ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • τ (base (coface 0 i)) z = 0 →
        ∃ g, τ (leg (𝟙 (b 0))) g = z := by
  let j := toCone B ≫ c
  let : ∀ d : ConeIndex B, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  have hσx : (toCone B ≫ X) ≫ q = j := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hX)
  have hσF : (toCone B ≫ F) ≫ q = j := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF)
  have hall : ∀ d : ConeIndex B, ∃ x, Nonempty (nerveSectionObj (toCone B ≫ X) hσx d ≅
      HomotopyCategory.mk ((InfinityCat.fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) x)) := by
    rintro ⟨a, ⟨k⟩⟩
    obtain ⟨θ⟩ := hne a
    fin_cases k
    · exact exists_iso_value_of_arrow hN hnoeth hfin hrel hi hσx (startHom θ) (hXc _) hx
    · exact exists_iso_value_of_arrow hN hnoeth hfin hrel hi hσx (leg θ) (hXc _) hx
  obtain ⟨act, hact⟩ := exists_supportedScalars hN hnoeth hfin hrel hi hσx hσF
    (fun _ => hXc _) (fun _ => hFc _) hall
  let := fun d : ConeIndex B => homModule (act d) (nerveSectionObj (toCone B ≫ F) hσF d)
  choose φ hφ using fun (d d' : ConeIndex B) (l : d ⟶ d') => exists_levelMap (j := j) l
  let zh := fun {d d' : ConeIndex B} (l : d ⟶ d') => CommDGAlgCat.zeroHomologyMap (φ d d' l)
  have hcomp : ∀ {d d' d'' : ConeIndex B} (l : d ⟶ d') (l' : d' ⟶ d'') x,
      zh (l ≫ l') x = zh l' (zh l x) := fun l l' x =>
    zeroHomologyMap_of_compStruct
      ((((nerve.nonempty_compStruct_iff l l' _).2 rfl).some).map j)
      (hφ _ _ l).1 (hφ _ _ l').1 (hφ _ _ _).1 x
  have hlegs : ∀ {a a' : B} (θ θ' : a ⟶ a'), zh (leg θ) = zh (leg θ') := fun θ θ' =>
    zeroHomologyMap_leg_eq θ θ' (hφ _ _ _).1 (hφ _ _ _).1
  let A := fun n => CommDGAlgCat.zeroHomology (levelAlgebra j (finish (b n))).1
  let : ∀ n, Algebra (CommDGAlgCat.zeroHomology (levelAlgebra j (start (b 0))).1) (A n) :=
    fun n => (zh (leg (v n))).toRingHom.toAlgebra
  let δ : ∀ n, Fin (n + 2) → (A n →ₐ[_] A (n + 1)) := fun n i =>
    { (zh (base (coface n i))).toRingHom with
      commutes' := fun r => ((hcomp (leg (v n)) (base (coface n i)) r).symm.trans
        (congrArg (fun l => zh l r) (ConeIndex.leg_comp_base _ _))).trans
          (DFunLike.congr_fun (hlegs (v n ≫ coface n i) (v (n + 1))) r) }
  let w : ∀ n, A 0 →ₐ[_] A n := fun n =>
    { (zh (base (v n))).toRingHom with
      commutes' := fun r => ((hcomp (leg (v 0)) (base (v n)) r).symm.trans
        (congrArg (fun l => zh l r) (ConeIndex.leg_comp_base _ _))).trans
          (DFunLike.congr_fun (hlegs (v 0 ≫ v n) (v n)) r) }
  have hδ' : ∀ n (i : Fin (n + 2)) (x : A n),
      δ (n + 1) i.succ (δ n 0 x) = δ (n + 1) 0 (δ n i x) := fun n i x =>
    ((hcomp _ _ x).symm.trans (congrArg (fun l => zh l x) ((ConeIndex.base_comp _ _).trans
      ((congrArg base (hδ n i)).trans (ConeIndex.base_comp _ _).symm)))).trans (hcomp _ _ x)
  have hw : ∀ n (i : Fin (n + 2)) (a : A 0), δ (n + 1) i.succ (w (n + 1) a) = w (n + 2) a :=
    fun n i a => (hcomp _ _ a).symm.trans
      (congrArg (fun l => zh l a) ((ConeIndex.base_comp _ _).trans (congrArg base (hv n i))))
  have hw₀ : ∀ a : A 0, δ 0 1 a = w 1 a := fun a =>
    congrArg (fun θ => zh (base θ) a) hv₁
  have hleg₀ : zh (leg (v 0)) = zh (leg (𝟙 (b 0))) := hlegs _ _
  have hbij : ∀ n, Function.Bijective
      (Algebra.TensorProduct.productMap (w (n + 1)) (δ n 0)) := fun n =>
    CommAlgCat.bijective_productMap_of_isPushout (k := k) _ _
      (fun r => DFunLike.congr_fun hleg₀ r) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (hpush n _ _ _ _ (hφ _ _ _).1 (hφ _ _ _).1 (hφ _ _ _).1 (hφ _ _ _).1)
  have : Module.FaithfullyFlat (CommDGAlgCat.zeroHomology (levelAlgebra j (start (b 0))).1)
      (A 0) := by
    show (zh (leg (v 0))).toRingHom.FaithfullyFlat
    rw [hleg₀]
    exact hff _ (hφ _ _ _).1
  let H := fun n => (nerveSectionObj (toCone B ≫ X) hσx (finish (b n)) ⟶
    nerveSectionObj (toCone B ≫ F) hσF (finish (b n)))
  choose hα hbc using fun (d d' : ConeIndex B) (l : d ⟶ d') =>
    hact l (φ d d' l) (hφ d d' l).1
  let sm := fun {d d' : ConeIndex B} (l : d ⟶ d') =>
    sectionHom hσx hσF (fun _ => hXc _) l (exists_transport_additive hN hnoeth hfin hrel hi _)
      (zh l).toRingHom (act d) (act d') (hα d d' l)
  let Φ := fun n => sm (leg (v n))
  let τ : ∀ n, Fin (n + 2) → (H n →+ H (n + 1)) := fun n i =>
    (sm (base (coface n i))).toAddMonoidHom
  have hτ : ∀ n i (a : A n) (z : H n), τ n i (a • z) = δ n i a • τ n i z := fun n i a z =>
    (sm (base (coface n i))).map_smulₛₗ a z
  have hτΦ : ∀ n i m, τ n i (Φ n m) = Φ (n + 1) m := fun n i m =>
    ((SupportConditions.sectionMap_comp hσx hσF (fun _ => hXc _) (leg (v n)) (base (coface n i))
      m).symm.trans (congrArg (fun l => sectionMap hσx hσF (fun _ => hXc _) l m)
        (ConeIndex.leg_comp_base _ _))).trans (sectionMap_leg_eq hX hF hXc _ _ m)
  have hΦ₀ : ∀ m, Φ 0 m = sectionMap hσx hσF (fun _ => hXc _) (leg (𝟙 (b 0))) m :=
    fun m => sectionMap_leg_eq hX hF hXc _ _ m
  refine ⟨fun n z hz => ?_, fun g g' h => ?_, fun z hz => ?_⟩
  · exact Algebra.exists_sum_cofaces_baseChange_eq δ w hδ' hw hw₀ hbij Φ
      (fun n => hbc _ _ (leg (v n))) τ hτ hτΦ n z hz
  · exact Algebra.injective_baseChange_zero δ w hw₀ hbij Φ (fun n => hbc _ _ (leg (v n))) τ hτ
      hτΦ ((hΦ₀ g).trans (h.trans (hΦ₀ g').symm))
  · obtain ⟨m, hm⟩ := Algebra.exists_baseChange_zero_eq δ w hw₀ hbij Φ
      (fun n => hbc _ _ (leg (v n))) τ hτ hτΦ z hz
    exact ⟨m, (hΦ₀ m).symm.trans hm⟩

end DerivedGeometry.Prestack

end
