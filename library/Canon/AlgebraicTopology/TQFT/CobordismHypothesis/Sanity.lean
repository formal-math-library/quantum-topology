import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Canon.Models.BlackboardPlane
import Canon.Models.ProductInterval

section

open CategoryTheory Limits Opposite Set Bundle Manifold Topology Simplicial
open scoped Manifold ContDiff Matrix

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

noncomputable section

universe u

namespace CategoryTheory.SpecialSegalGammaObject

variable {n : ℕ} (S : SpecialSegalGammaObject.{u} n)

theorem nonempty_unit (k : Fin n → SimplexCategoryᵒᵖ) :
    Nonempty ((S.toGamma.obj (0 : ℕ)).obj k) :=
  ((S.special_zero k).1.2 (ZerothHomotopy.mk PUnit.unit)).elim fun a _ =>
    (ZerothHomotopy.mk_surjective a).elim fun x _ => ⟨x⟩

theorem unit_pathComponent_eq (k : Fin n → SimplexCategoryᵒᵖ)
    (x y : (S.toGamma.obj (0 : ℕ)).obj k) : ZerothHomotopy.mk x = ZerothHomotopy.mk y :=
  (S.special_zero k).1.1 rfl

def collapse (l : ℕ) (i : Fin l) : @Quiver.Hom Γᵒᵖ _ l (1 : ℕ) :=
  InducedCategory.homMk ⟨fun x => x.bind fun j => if j = i then some 0 else none, rfl⟩

theorem exists_special_two (k : Fin n → SimplexCategoryᵒᵖ) (y₀ y₁ : (S.toGamma.obj (1 : ℕ)).obj k) :
    ∃ x : (S.toGamma.obj (2 : ℕ)).obj k,
      Joined (((S.toGamma.map (collapse 2 0)).app k).hom.hom x) y₀ ∧
      Joined (((S.toGamma.map (collapse 2 1)).app k).hom.hom x) y₁ := by
  let pt := DeltaGenerated.of PUnit.{u + 1}
  let c : ∀ i : Fin 2, pt ⟶ (S.toGamma.obj (1 : ℕ)).obj k := fun i =>
    ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => ![y₀, y₁] i, continuous_const⟩)
  obtain ⟨a, ha⟩ := (S.special 2 k).1.2 (ZerothHomotopy.mk ((Pi.lift c).hom.hom PUnit.unit))
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  let F : ∀ i : Fin 2, (S.toGamma.obj (2 : ℕ)).obj k ⟶ (S.toGamma.obj (1 : ℕ)).obj k :=
    fun i => (S.toGamma.map (collapse 2 i)).app k
  have hx : Joined ((Pi.lift F).hom.hom x) ((Pi.lift c).hom.hom PUnit.unit) := Quotient.exact ha
  have key : ∀ i : Fin 2, Joined ((F i).hom.hom x) (![y₀, y₁] i) := fun i => by
    have h := hx.map (Pi.π (fun _ : Fin 2 => (S.toGamma.obj (1 : ℕ)).obj k) i).hom.hom.continuous
    have e₁ := congrArg (fun m => m.hom.hom x) (Pi.lift_π F i)
    have e₂ := congrArg (fun m => m.hom.hom PUnit.unit) (Pi.lift_π c i)
    have h' : Joined ((F i).hom.hom x) ((c i).hom.hom PUnit.unit) := by
      rw [← e₁, ← e₂]; exact h
    exact h'
  exact ⟨x, key 0, key 1⟩

end CategoryTheory.SpecialSegalGammaObject

namespace CategoryTheory.SpecialSegalGammaObject

theorem weakHomotopyEquivalences_of_subsingleton {X Y : DeltaGenerated.{u}}
    (hX : Subsingleton X) (hY : Subsingleton Y) (x₀ : X) (f : X ⟶ Y) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  have hπ : ∀ {Z : DeltaGenerated.{u}}, Subsingleton Z → ∀ (m : ℕ) (z : Z),
      Subsingleton (HomotopyGroup (Fin m) Z z) := fun hZ m z =>
    ⟨fun a b => Quotient.inductionOn₂ a b fun p q => congrArg _ (Subtype.ext
      (ContinuousMap.ext fun _ => hZ.elim _ _))⟩
  refine ⟨⟨fun a b _ => ?_, fun b => ⟨ZerothHomotopy.mk x₀, ?_⟩⟩, fun m x => ⟨fun a b _ => ?_,
    fun b => ⟨default, ?_⟩⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact congrArg _ (hX.elim _ _)
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact congrArg _ (hY.elim _ _)
  · exact (hπ hX m x).elim a b
  · exact (hπ hY m _).elim _ b

theorem subsingleton_of_hom_ext {Z : DeltaGenerated.{u}}
    (h : ∀ f g : DeltaGenerated.of PUnit.{u + 1} ⟶ Z, f = g) : Subsingleton Z :=
  ⟨fun a b => congrArg (fun f : DeltaGenerated.of PUnit.{u + 1} ⟶ Z => f.hom.hom PUnit.unit)
    (h (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => a, continuous_const⟩))
      (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => b, continuous_const⟩)))⟩

theorem hom_ext_of_subsingleton {Z W : DeltaGenerated.{u}} (hW : Subsingleton W) (f g : Z ⟶ W) :
    f = g :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => hW.elim _ _))

theorem subsingleton_segalTarget (X : SimplicialObject DeltaGenerated.{u})
    (hX : ∀ k, Subsingleton (X.obj k)) (m : ℕ) : Subsingleton (X.segalTarget m) :=
  subsingleton_of_hom_ext fun _ _ => Multiequalizer.hom_ext _ _ _ fun a =>
    hom_ext_of_subsingleton (by rcases a with _ | _ <;> exact hX _) _ _

abbrev pointSpace (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{u} :=
  (Functor.const _).obj (DeltaGenerated.of PUnit.{u + 1})

def point (n : ℕ) : SpecialSegalGammaObject.{u} n where
  toGamma := (Functor.const _).obj (pointSpace n)
  satisfiesStrictSegal _ _ _ m := weakHomotopyEquivalences_of_subsingleton ⟨fun _ _ => rfl⟩
    (subsingleton_segalTarget _ (fun _ => ⟨fun _ _ => rfl⟩) m) PUnit.unit _
  globular _ _ _ _ := weakHomotopyEquivalences_of_subsingleton ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩ PUnit.unit _
  special_zero _ := weakHomotopyEquivalences_of_subsingleton ⟨fun _ _ => rfl⟩
    ⟨fun _ _ => rfl⟩ PUnit.unit _
  special _ _ := weakHomotopyEquivalences_of_subsingleton ⟨fun _ _ => rfl⟩
    (subsingleton_of_hom_ext fun _ _ => Pi.hom_ext _ _ fun _ =>
      hom_ext_of_subsingleton ⟨fun _ _ => rfl⟩ _ _) PUnit.unit _

end CategoryTheory.SpecialSegalGammaObject

namespace Bordism.StableParameters

variable {d : ℕ} (D : StableParameters.{u} 1 d)

abbrev singular : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u :=
  Functor.uncurry.obj (Functor.pi' (fun _ => 𝟭 SimplexCategoryᵒᵖ) ⋙ D.bordism ⋙
    DeltaGenerated.deltaGeneratedToTop ⋙ TopCat.toSSet)

abbrev diagonal₂ : SSet.Truncated.{u} 2 :=
  (SSet.truncation 2).obj (Functor.diag _ ⋙ D.singular)

abbrev edge {a b : D.singular.obj (op ⦋0⦌, op ⦋0⦌)} (e : D.singular.obj (op ⦋1⦌, op ⦋1⦌))
    (ha : D.singular.map ((SimplexCategory.δ 1).op, (SimplexCategory.δ 1).op) e = a)
    (hb : D.singular.map ((SimplexCategory.δ 0).op, (SimplexCategory.δ 0).op) e = b) :
    (SSet.Truncated.HomotopyCategory.mk a : D.cobordismCategory) ⟶
      SSet.Truncated.HomotopyCategory.mk b :=
  SSet.Truncated.HomotopyCategory.homMk ⟨e, ha, hb⟩

theorem nonempty_cobordismCategory_equiv :
    Nonempty (D.cobordismCategory ≃
      DeltaGenerated.deltaGeneratedToTop.obj (D.bordism.obj fun _ => op ⦋0⦌)) :=
  let e₁ : D.cobordismCategory ≃ D.singular.obj (op ⦋0⦌, op ⦋0⦌) :=
    SSet.hoFunctor.obj.equiv (Functor.diag _ ⋙ D.singular)
  let e₂ : D.singular.obj (op ⦋0⦌, op ⦋0⦌) ≃
      DeltaGenerated.deltaGeneratedToTop.obj (D.bordism.obj fun _ => op ⦋0⦌) :=
    TopCat.toSSetObj₀Equiv
  ⟨e₁.trans e₂⟩

theorem isEmpty_cobordismCategory (h : ∀ p, IsEmpty (D.params p).Ψ) :
    IsEmpty D.cobordismCategory := by
  obtain ⟨e⟩ := D.nonempty_cobordismCategory_equiv
  refine ⟨fun x => ?_⟩
  let F := Functor.ofSequence D.connect ⋙ (Functor.whiskeringRight _ _ _).obj
    DeltaGenerated.deltaGeneratedToTop
  let k : Fin 1 → SimplexCategoryᵒᵖ := fun _ => op ⦋0⦌
  let c : Cocone (F ⋙ (evaluation _ _).obj k) :=
    { pt := TopCat.of PEmpty.{u + 1}
      ι := { app p := TopCat.ofHom ⟨fun x => (h p).elim x.1.2,
               continuous_of_const fun x => (h p).elim x.1.2⟩
             naturality p q f := by ext x; exact (h p).elim x.1.2 } }
  exact (((colimitObjIsoColimitCompEvaluation F k).hom ≫ colimit.desc _ c) (e x)).elim

open SimplexCategory in
theorem bordism_comp_isotopy (p : D.singular.obj (op ⦋1⦌, op ⦋1⦌))
    {a b c e : D.singular.obj (op ⦋0⦌, op ⦋0⦌)}
    (ha : D.singular.map ((δ 1).op, (δ 1).op) (D.singular.map (𝟙 _, (σ 0 ≫ δ 1).op) p) = a)
    (hb : D.singular.map ((δ 0).op, (δ 0).op) (D.singular.map (𝟙 _, (σ 0 ≫ δ 1).op) p) = b)
    (hb' : D.singular.map ((δ 1).op, (δ 1).op) (D.singular.map ((σ 0 ≫ δ 0).op, 𝟙 _) p) = b)
    (he : D.singular.map ((δ 0).op, (δ 0).op) (D.singular.map ((σ 0 ≫ δ 0).op, 𝟙 _) p) = e)
    (ha' : D.singular.map ((δ 1).op, (δ 1).op) (D.singular.map ((σ 0 ≫ δ 1).op, 𝟙 _) p) = a)
    (hc : D.singular.map ((δ 0).op, (δ 0).op) (D.singular.map ((σ 0 ≫ δ 1).op, 𝟙 _) p) = c)
    (hc' : D.singular.map ((δ 1).op, (δ 1).op) (D.singular.map (𝟙 _, (σ 0 ≫ δ 0).op) p) = c)
    (he' : D.singular.map ((δ 0).op, (δ 0).op) (D.singular.map (𝟙 _, (σ 0 ≫ δ 0).op) p) = e) :
    D.edge _ ha hb ≫ D.edge _ hb' he = D.edge _ ha' hc ≫ D.edge _ hc' he' := by
  have key : ∀ {X Y : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {f g : X ⟶ Y}, f.1.unop = g.1.unop →
      f.2.unop = g.2.unop → ∀ x, D.singular.map f x = D.singular.map g x :=
    fun h₁ h₂ _ => by rw [Prod.ext (Quiver.Hom.unop_inj h₁) (Quiver.Hom.unop_inj h₂)]
  have hpa : D.singular.map ((δ 1).op, (δ 1).op) p = a := by
    rw [← ha, ← Functor.map_comp_apply]
    exact key (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) p
  have hpe : D.singular.map ((δ 0).op, (δ 0).op) p = e := by
    rw [← he, ← Functor.map_comp_apply]
    exact key (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) p
  unfold edge
  refine (SSet.Truncated.HomotopyCategory.homMk_comp_homMk (V := D.diagonal₂)
      (e₀₂ := ⟨p, hpa, hpe⟩) ⟨D.singular.map ((σ 1).op, (σ 0).op) p, ?_, ?_, ?_⟩).trans
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk (V := D.diagonal₂)
      (e₀₂ := ⟨p, hpa, hpe⟩) ⟨D.singular.map ((σ 0).op, (σ 1).op) p, ?_, ?_, ?_⟩).symm
  all_goals first
    | change D.singular.map (_, _) (D.singular.map _ p) = D.singular.map _ p
      rw [← Functor.map_comp_apply]
      exact key (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) p
    | change D.singular.map (_, _) (D.singular.map _ p) = p
      rw [← Functor.map_comp_apply]
      exact (key (g := 𝟙 _) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
        p).trans (Functor.map_id_apply _ _ _)

end Bordism.StableParameters

namespace Bordism.FramedSurfaceGerm

theorem germEquiv_refl (a : FramedSurfaceGerm.{u}) : a.GermEquiv a :=
  ⟨univ, isOpen_univ, subset_univ _, id, contMDiffOn_id, injOn_id _, by simp, image_id _,
    by simp, fun x _ v => by rw [mfderiv_id]; rfl⟩

theorem germEquiv_of_framing_eqOn (a : FramedSurfaceGerm.{u})
    (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : a.S → Type))
    (U : Set a.S) (hU : IsOpen U) (hcore : a.core ⊆ U)
    (h : ∀ x ∈ U, ∀ v : TangentSpace (𝓡 2) x,
      (φ.toTrivialization ⟨x, v⟩).2 = (a.framing.toTrivialization ⟨x, v⟩).2) :
    a.GermEquiv { a with framing := φ } :=
  ⟨U, hU, hcore, id, contMDiffOn_id, injOn_id _, by simpa using hU, image_id _, by simp,
    fun x hx v => by rw [mfderiv_id]; exact h x hx v⟩

theorem core_ne_mixed (a : FramedSurfaceGerm.{u}) (e : a.line ≃ₜ ℝ) :
    ((↑) ⁻¹' a.core : Set a.line) ≠ e ⁻¹' (Icc 0 1 ∪ {2}) := by
  intro h
  rcases a.finite_or_regularClosed with hfin | hreg
  · have hc : (e ⁻¹' (Icc 0 1 ∪ {2})).Finite := h ▸ hfin.preimage Subtype.val_injective.injOn
    have := hc.image e
    rw [e.image_preimage] at this
    exact Set.Icc_infinite (zero_lt_one' ℝ) (this.subset subset_union_left)
  · rw [h, ← e.preimage_interior, ← e.preimage_closure,
      interior_union_isClosed_of_interior_empty isClosed_Icc (interior_singleton 2),
      interior_Icc, closure_Ioo zero_ne_one] at hreg
    have h2 : (2 : ℝ) ∈ Icc 0 1 := by
      rw [e.surjective.preimage_injective hreg]; exact Or.inr rfl
    norm_num at h2

theorem Germ.mk_eq_mk_of_core_eq_empty {a b : FramedSurfaceGerm.{u}} (ha : a.core = ∅)
    (hb : b.core = ∅) : Germ.mk a = Germ.mk b := by
  have key : ∀ {c d : FramedSurfaceGerm.{u}}, c.core = ∅ → d.core = ∅ → (c.S → d.S) →
      c.GermEquiv d := fun hc hd f =>
    ⟨∅, isOpen_empty, hc.subset, f, contMDiffOn_empty, injOn_empty _, by simp,
      by simp [hc, hd], by simp, fun _ hx => hx.elim⟩
  rcases isEmpty_or_nonempty b.S with hbS | hbS
  · exact Quot.eqvGen_sound
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (key hb ha isEmptyElim)))
  · exact Quot.eqvGen_sound
      (Relation.EqvGen.rel _ _ (key ha hb fun _ => Classical.arbitrary b.S))

end Bordism.FramedSurfaceGerm

namespace ClosedOrientedManifold.Cobordism

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁)

theorem mem_coorientation_inclIn_iff_neg_mem (y₀ : Y₀) (y₁ : Y₁)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    v ∈ W.coorientation (W.inclIn y₀) ↔ -v ∈ W.coorientation (W.inclOut y₁) := by
  have h : W.inclOut y₁ ∉ range W.inclIn := fun h =>
    Set.disjoint_left.1 W.disjoint_range h ⟨y₁, rfl⟩
  unfold coorientation
  rw [if_pos (mem_range_self y₀), if_neg h, if_pos (mem_range_self y₁)]
  change 0 < WithLp.ofLp v.2 0 ↔ WithLp.ofLp (-v).2 0 < 0
  simp

theorem mem_range_inclIn_iff (x : W.W) (hx : x ∈ range W.inclIn ∪ range W.inclOut) :
    x ∈ range W.inclIn ↔ ((0, WithLp.toLp 2 fun _ => (1 : ℝ)) : TangentSpace (𝓑 n) x) ∈
      W.coorientation x := by
  by_cases hin : x ∈ range W.inclIn
  · unfold coorientation
    rw [if_pos hin]
    exact iff_of_true hin (one_pos : (0 : ℝ) < 1)
  · unfold coorientation
    rw [if_neg hin, if_pos (hx.resolve_left hin)]
    exact iff_of_false hin (not_lt.2 zero_le_one : ¬ (1 : ℝ) < 0)

end ClosedOrientedManifold.Cobordism

end

end

noncomputable section

open CategoryTheory Limits Opposite Set Bundle Manifold Topology Simplicial
open scoped Manifold ContDiff

universe u

namespace CobordismHypothesisTerms.NatGammaModel

theorem weakHomotopyEquivalences_of_isIso {X Y : DeltaGenerated.{u}} (f : X ⟶ Y) (hf : IsIso f) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  obtain ⟨g, hfg, hgf⟩ := hf.out
  have hgf' : ∀ x, g.hom.hom (f.hom.hom x) = x := fun x =>
    congrArg (fun h : X ⟶ X => h.hom.hom x) hfg
  have hfg' : ∀ y, f.hom.hom (g.hom.hom y) = y := fun y =>
    congrArg (fun h : Y ⟶ Y => h.hom.hom y) hgf
  refine ⟨⟨fun a b hab => ?_, fun b => ?_⟩, fun n x => ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    change ZerothHomotopy.mk (f.hom.hom a) = ZerothHomotopy.mk (f.hom.hom b) at hab
    have h : Joined (f.hom.hom a) (f.hom.hom b) := Quotient.exact hab
    have h' := h.map g.hom.hom.continuous
    rw [hgf', hgf'] at h'
    exact ZerothHomotopy.sound h'.somePath
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨ZerothHomotopy.mk (g.hom.hom b), congrArg ZerothHomotopy.mk (hfg' b)⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    try simp only [Quotient.map'_mk''] at hab
    have h2 := ContinuousMap.HomotopicRel.comp_continuousMap (Quotient.exact' hab) g.hom.hom
    have e1 : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun t => hgf' _
    have e2 : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun t => hgf' _
    refine Quotient.sound' ?_
    show p.1.HomotopicRel q.1 (Cube.boundary (Fin n))
    rw [← e1, ← e2]
    exact h2
  · induction b using Quotient.inductionOn' with | h q => ?_
    refine ⟨Quotient.mk' ⟨g.hom.hom.comp q.1, fun t ht => ?_⟩, ?_⟩
    · rw [ContinuousMap.comp_apply, q.2 t ht, hgf']
    · exact congrArg Quotient.mk' (GenLoop.ext _ _ fun t => hfg' (q t))

section ConstComp

variable {J : Type*} [Category J] (F : SimplexCategoryᵒᵖ ⥤ J) (D : DeltaGenerated.{u})

abbrev constComp : SimplicialObject DeltaGenerated.{u} := F ⋙ (Functor.const J).obj D

theorem weakHomotopyEquivalences_constComp_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    DeltaGenerated.weakHomotopyEquivalences ((constComp F D).map f) :=
  weakHomotopyEquivalences_of_isIso _ (by change IsIso (𝟙 D); infer_instance)

theorem ι_spineIndex_inl (m : ℕ) (j : Fin (m + 1)) :
    Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl j) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl 0) := by
  have hc : ∀ i : Fin m, Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl i.castSucc) := fun i => by
    have h := Multiequalizer.condition ((constComp F D).spineIndex m) (Sum.inl i)
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  have hs : ∀ i : Fin m, Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl i.succ) := fun i => by
    have h := Multiequalizer.condition ((constComp F D).spineIndex m) (Sum.inr i)
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← hs i, hc i, ih]

theorem ι_spineIndex_inr (m : ℕ) (i : Fin m) :
    Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl 0) := by
  have h := Multiequalizer.condition ((constComp F D).spineIndex m) (Sum.inr i)
  have hs : Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl i.succ) := by
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  exact hs.trans (ι_spineIndex_inl F D m i.succ)

theorem isIso_segalMap_constComp (m : ℕ) : IsIso ((constComp F D).segalMap m) := by
  refine ⟨Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl 0), ?_, ?_⟩
  · exact Multiequalizer.lift_ι _ _ _ _ _
  · refine Multiequalizer.hom_ext _ _ _ fun a => ?_
    rcases a with j | i
    · have e : (constComp F D).segalMap m ≫
          Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl j) = 𝟙 D :=
        Multiequalizer.lift_ι _ _ _ _ _
      exact (Category.assoc _ _ _).trans ((whisker_eq _ e).trans ((Category.comp_id _).trans
        ((ι_spineIndex_inl F D m j).symm.trans (Category.id_comp _).symm)))
    · have e : (constComp F D).segalMap m ≫
          Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) = 𝟙 D :=
        Multiequalizer.lift_ι _ _ _ _ _
      exact (Category.assoc _ _ _).trans ((whisker_eq _ e).trans ((Category.comp_id _).trans
        ((ι_spineIndex_inr F D m i).symm.trans (Category.id_comp _).symm)))

theorem weakHomotopyEquivalences_segalMap_constComp (m : ℕ) :
    DeltaGenerated.weakHomotopyEquivalences ((constComp F D).segalMap m) :=
  weakHomotopyEquivalences_of_isIso _ (isIso_segalMap_constComp F D m)

end ConstComp

local instance isGeneratedBy_of_discreteTopology {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] :
    IsGeneratedBy X Y :=
  (IsGeneratedBy.iff_le_generatedBy (X := X) (Y := Y)).2
    ((DiscreteTopology.eq_bot (α := Y)).le.trans bot_le)

section Gamma

variable {M : Type u} [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]

variable (M) in
abbrev pt (l : ℕ) : DeltaGenerated.{u} := DeltaGenerated.of (Fin l → M)

def ptHom {l l' : ℕ} (f : (Fin l → M) → (Fin l' → M)) : pt M l ⟶ pt M l' :=
  ObjectProperty.homMk (TopCat.ofHom ⟨f, (continuous_of_discreteTopology : Continuous f)⟩)

omit [AddCommMonoid M] in
theorem ptHom_apply {l l' : ℕ} (f : (Fin l → M) → (Fin l' → M)) (m : Fin l → M) :
    (ptHom f).hom.hom m = f m :=
  rfl

omit [AddCommMonoid M] in
theorem ptHom_id {l : ℕ} (f : (Fin l → M) → (Fin l → M)) (hf : ∀ m, f m = m) :
    ptHom f = 𝟙 (pt M l) :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun m => hf m))

omit [AddCommMonoid M] in
theorem ptHom_comp {l l' l'' : ℕ} (f : (Fin l → M) → (Fin l' → M))
    (g : (Fin l' → M) → (Fin l'' → M)) : ptHom f ≫ ptHom g = ptHom (g ∘ f) :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

def pushforward {l l' : ℕ} (φ : Option (Fin l) → Option (Fin l')) (m : Fin l → M)
    (j : Fin l') : M :=
  ∑ i : Fin l, if φ (some i) = some j then m i else 0

omit [TopologicalSpace M] [DiscreteTopology M] in
theorem pushforward_id {l : ℕ} (m : Fin l → M) :
    pushforward (id : Option (Fin l) → Option (Fin l)) m = m := by
  funext j
  simp [pushforward]

omit [TopologicalSpace M] [DiscreteTopology M] in
theorem sum_ite_pushforward_aux {l' l'' : ℕ} (ψ : Option (Fin l') → Option (Fin l''))
    (hψ : ψ none = none) (o : Option (Fin l')) (a : M) (j : Fin l'') :
    (∑ j' : Fin l', if ψ (some j') = some j then (if o = some j' then a else 0) else 0) =
      if ψ o = some j then a else 0 := by
  cases o with
  | none => simp [hψ]
  | some j₀ =>
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j' _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

omit [TopologicalSpace M] [DiscreteTopology M] in
theorem pushforward_comp {l l' l'' : ℕ} (φ : Option (Fin l) → Option (Fin l'))
    (ψ : Option (Fin l') → Option (Fin l'')) (hψ : ψ none = none) (m : Fin l → M) :
    pushforward (ψ ∘ φ) m = pushforward ψ (pushforward φ m) := by
  funext j
  simp only [pushforward, Function.comp_apply]
  calc (∑ i : Fin l, if ψ (φ (some i)) = some j then m i else 0)
      = ∑ i : Fin l, ∑ j' : Fin l',
          if ψ (some j') = some j then (if φ (some i) = some j' then m i else 0) else 0 :=
        Finset.sum_congr rfl fun i _ => (sum_ite_pushforward_aux ψ hψ (φ (some i)) (m i) j).symm
    _ = ∑ j' : Fin l', ∑ i : Fin l,
          if ψ (some j') = some j then (if φ (some i) = some j' then m i else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ j' : Fin l', if ψ (some j') = some j then
          (∑ i : Fin l, if φ (some i) = some j' then m i else 0) else 0 :=
        Finset.sum_congr rfl fun j' _ => by
          by_cases h : ψ (some j') = some j <;> simp [h]

def collapseFun {l : ℕ} (i : Fin l) (x : Option (Fin l)) : Option (Fin 1) :=
  x.bind fun j => if j = i then some 0 else none

omit [TopologicalSpace M] [DiscreteTopology M] in
theorem pushforward_collapseFun {l : ℕ} (i : Fin l) (m : Fin l → M) (j : Fin 1) :
    pushforward (collapseFun i) m j = m i := by
  have hj : j = 0 := Fin.fin_one_eq_zero j
  subst hj
  simp only [pushforward, collapseFun]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

variable (M) in
def gammaObj (n : ℕ) : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u} where
  obj l := (Functor.const _).obj (pt M l)
  map {l l'} φ := (Functor.const _).map (ptHom (pushforward φ.hom.toFun))
  map_id l := by
    have h : pushforward (𝟙 l : l ⟶ l).hom.toFun = (id : (Fin l → M) → Fin l → M) :=
      funext fun m => pushforward_id m
    rw [h, ptHom_id id fun _ => rfl, CategoryTheory.Functor.map_id]
  map_comp {l l' l''} f g := by
    have h : pushforward (f ≫ g).hom.toFun =
        pushforward g.hom.toFun ∘ pushforward (M := M) f.hom.toFun :=
      funext fun m => pushforward_comp f.hom.toFun g.hom.toFun g.hom.map_point m
    rw [h, ← ptHom_comp, CategoryTheory.Functor.map_comp]

omit [AddCommMonoid M] in
variable (M) in
theorem subsingleton_pt_zero : Subsingleton (pt M 0) :=
  inferInstanceAs (Subsingleton (Fin 0 → M))

variable (M) in
def ptZero : pt M 0 := (show Fin 0 → M from fun i => Fin.elim0 i)

variable (M) in
def collapseFan (l : ℕ) : Fan fun _ : Fin l => pt M 1 :=
  Fan.mk (pt M l) fun i => ptHom (pushforward (collapseFun i))

variable (M) in
def collapseLift {l : ℕ} (s : Fan fun _ : Fin l => pt M 1) : s.pt ⟶ pt M l :=
  ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => (fun i : Fin l => (s.proj i).hom.hom x 0 : Fin l → M),
      continuous_pi fun i => (continuous_apply (0 : Fin 1)).comp (s.proj i).hom.hom.continuous⟩)

variable (M) in
def collapseFan_isLimit (l : ℕ) : IsLimit (collapseFan M l) :=
  Fan.IsLimit.mk _ (fun s => collapseLift M s)
    (fun s i => ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun x =>
      funext fun j => by
        show pushforward (collapseFun i) (fun i' => (s.proj i').hom.hom x 0) j =
          (s.proj i).hom.hom x j
        exact (pushforward_collapseFun i _ j).trans
          (congrArg ((s.proj i).hom.hom x) (Subsingleton.elim (0 : Fin 1) j)))))
    (fun s m hm => ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun x =>
      funext fun i => by
        show m.hom.hom x i = (s.proj i).hom.hom x 0
        exact (pushforward_collapseFun i (m.hom.hom x) 0).symm.trans
          (congrArg (fun φ : s.pt ⟶ pt M 1 => φ.hom.hom x 0) (hm i)))))

variable (M) in
theorem isIso_collapseLift (l : ℕ) :
    IsIso (Pi.lift fun i : Fin l => ptHom (pushforward (M := M) (collapseFun i))) := by
  have h : (Pi.lift fun i : Fin l => ptHom (pushforward (M := M) (collapseFun i))) =
      (IsLimit.conePointUniqueUpToIso (collapseFan_isLimit M l) (limit.isLimit _)).hom :=
    Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π]
      exact (IsLimit.conePointUniqueUpToIso_hom_comp (collapseFan_isLimit M l)
        (limit.isLimit _) ⟨i⟩).symm
  rw [h]
  exact ⟨_, Iso.hom_inv_id _, Iso.inv_hom_id _⟩

variable (M) in
def ofAddCommMonoid (n : ℕ) : SpecialSegalGammaObject.{u} n where
  toGamma := gammaObj M n
  satisfiesStrictSegal l p k m := weakHomotopyEquivalences_segalMap_constComp _ _ m
  globular l p k k' :=
    weakHomotopyEquivalences_of_isIso _ (by change IsIso (𝟙 (pt M l)); infer_instance)
  special_zero k :=
    CategoryTheory.SpecialSegalGammaObject.weakHomotopyEquivalences_of_subsingleton
      (subsingleton_pt_zero M) ⟨fun _ _ => rfl⟩ (ptZero M) _
  special l k := weakHomotopyEquivalences_of_isIso _ (isIso_collapseLift M l)

end Gamma

def natGamma (n : ℕ) : SpecialSegalGammaObject.{0} n :=
  ofAddCommMonoid (M := ℕ) n

theorem natGamma_nondegenerate (n : ℕ) (k : Fin n → SimplexCategoryᵒᵖ) :
    ∃ x y : ((natGamma n).toGamma.obj (1 : ℕ)).obj k,
      ZerothHomotopy.mk x ≠ ZerothHomotopy.mk y := by
  refine ⟨(fun _ => 0 : Fin 1 → ℕ), (fun _ => 1 : Fin 1 → ℕ), fun h => ?_⟩
  obtain ⟨γ⟩ : Joined (fun _ => 0 : Fin 1 → ℕ) (fun _ => 1) := Quotient.exact h
  have e := PreconnectedSpace.constant (Y := Fin 1 → ℕ) inferInstance γ.continuous
    (x := 0) (y := 1)
  simpa using congrFun e 0

def natGammaOne : SpecialSegalGammaObject.{0} 1 :=
  natGamma 1

end CobordismHypothesisTerms.NatGammaModel

namespace Given_0d331bf4

namespace GivenExample

open CategoryTheory
def target : Prop :=
  ∃ (S : CategoryTheory.SpecialSegalGammaObject.{0} 1)
      (e : ∀ k : Fin 1 → SimplexCategoryᵒᵖ, ((S.toGamma.obj (1 : ℕ)).obj k) ≃ ℕ),
    (∀ (l : ℕ) (k : Fin 1 → SimplexCategoryᵒᵖ), DiscreteTopology ((S.toGamma.obj l).obj k)) ∧
    (∀ (k k' : Fin 1 → SimplexCategoryᵒᵖ) (θ : k ⟶ k') (a : (S.toGamma.obj (1 : ℕ)).obj k),
        e k' (((S.toGamma.obj (1 : ℕ)).map θ).hom.hom a) = e k a) ∧
    ∀ (k : Fin 1 → SimplexCategoryᵒᵖ) (a : (S.toGamma.obj (2 : ℕ)).obj k),
      e k (((S.toGamma.map (X := (2 : ℕ)) (Y := (1 : ℕ)) (InducedCategory.homMk
          ⟨fun x => x.bind fun _ => some 0, rfl⟩)).app k).hom.hom a) =
        e k (((S.toGamma.map (X := (2 : ℕ)) (Y := (1 : ℕ)) (InducedCategory.homMk
            ⟨fun x => x.bind fun j => if j = 0 then some 0 else none, rfl⟩)).app k).hom.hom a) +
        e k (((S.toGamma.map (X := (2 : ℕ)) (Y := (1 : ℕ)) (InducedCategory.homMk
            ⟨fun x => x.bind fun j => if j = 1 then some 0 else none, rfl⟩)).app k).hom.hom a)

end GivenExample

namespace GivenExample

open CategoryTheory Limits Topology Topology.Homotopy

namespace Sol

theorem whe_of_inverse {X Y : DeltaGenerated.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : ∀ x, g.hom.hom (f.hom.hom x) = x) (hgf : ∀ y, f.hom.hom (g.hom.hom y) = y) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b
    induction a using ZerothHomotopy.rec with
    | mk x =>
    induction b using ZerothHomotopy.rec with
    | mk x' =>
    intro h
    have h' : Joined (f.hom.hom x) (f.hom.hom x') := Quotient.exact h
    have h'' := h'.map g.hom.hom.continuous
    rw [hfg, hfg] at h''
    exact Quotient.sound h''
  · intro b
    induction b using ZerothHomotopy.rec with
    | mk y =>
    exact ⟨ZerothHomotopy.mk (g.hom.hom y), congrArg ZerothHomotopy.mk (hgf y)⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
    intro h
    have h' := Quotient.exact h
    apply Quotient.sound
    have h'' := ContinuousMap.HomotopicRel.comp_continuousMap h' g.hom.hom
    have hp : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := by ext t; exact hfg _
    have hq : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := by ext t; exact hfg _
    rw [hp, hq] at h''
    exact h''
  · intro b
    induction b using Quotient.inductionOn with
    | _ q =>
    refine ⟨Quotient.mk _ ⟨g.hom.hom.comp q.1, fun t ht => ?_⟩, ?_⟩
    · show g.hom.hom (q.1 t) = x
      rw [q.2 t ht, hfg]
    · apply congrArg (Quotient.mk _)
      apply Subtype.ext
      ext t
      exact hgf _

theorem whe_of_iso {X Y : DeltaGenerated.{0}} (e : X ≅ Y) :
    DeltaGenerated.weakHomotopyEquivalences e.hom :=
  whe_of_inverse e.hom e.inv
    (fun x => congrArg (fun φ : X ⟶ X => φ.hom.hom x) e.hom_inv_id)
    (fun y => congrArg (fun φ : Y ⟶ Y => φ.hom.hom y) e.inv_hom_id)

abbrev Gam : Type := InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

instance instDG (l : ℕ) : DeltaGeneratedSpace (Fin l → ℕ) :=
  Topology.IsGeneratedBy.iff_le_generatedBy.2
    (by rw [DiscreteTopology.eq_bot (α := Fin l → ℕ)]; exact bot_le)

abbrev gObj (l : ℕ) : DeltaGenerated.{0} := DeltaGenerated.of (Fin l → ℕ)

def gMapFun {l m : ℕ} (f : Option (Fin l) → Option (Fin m)) (a : Fin l → ℕ) : Fin m → ℕ :=
  fun j => ∑ i, if f (some i) = some j then a i else 0

theorem gMapFun_id {l : ℕ} (a : Fin l → ℕ) :
    gMapFun (id : Option (Fin l) → Option (Fin l)) a = a := by
  funext j
  simp [gMapFun]

theorem gMapFun_comp {l m n : ℕ} (f : Option (Fin l) → Option (Fin m))
    (g : Option (Fin m) → Option (Fin n)) (hg : g none = none) (a : Fin l → ℕ) :
    gMapFun (g ∘ f) a = gMapFun g (gMapFun f a) := by
  funext k
  simp only [gMapFun, Function.comp_apply]
  have h1 : ∀ j : Fin m,
      (if g (some j) = some k then ∑ i, (if f (some i) = some j then a i else 0) else 0)
        = ∑ i, if f (some i) = some j ∧ g (some j) = some k then a i else 0 := by
    intro j
    by_cases h : g (some j) = some k
    · simp [h]
    · simp [h]
  have h2 : ∀ (c : ℕ) (o : Option (Fin m)), (if g o = some k then c else 0)
      = ∑ j, if o = some j ∧ g (some j) = some k then c else 0 := by
    intro c o
    cases o with
    | none => simp [hg]
    | some j0 =>
      simp only [Option.some.injEq]
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h2 (a i) (f (some i))

def gMap {l m : Gam} (f : l ⟶ m) : gObj l ⟶ gObj m :=
  ObjectProperty.homMk (TopCat.ofHom ⟨gMapFun f.hom.toFun, continuous_of_discreteTopology⟩)

def G : Gam ⥤ DeltaGenerated.{0} where
  obj l := gObj l
  map f := gMap f
  map_id l := by
    apply ObjectProperty.hom_ext
    ext a j
    exact congrFun (gMapFun_id a) j
  map_comp {l m n} f g := by
    apply ObjectProperty.hom_ext
    ext a j
    exact congrFun (gMapFun_comp f.hom.toFun g.hom.toFun g.hom.map_point a) j

section Segal

variable (A : DeltaGenerated.{0})

abbrev cst : SimplicialObject DeltaGenerated.{0} := (Functor.const SimplexCategoryᵒᵖ).obj A

noncomputable def vtx (n : ℕ) (j : Fin (n + 1)) : (cst A).segalTarget n ⟶ A :=
  Multiequalizer.ι ((cst A).spineIndex n) (Sum.inl j)

noncomputable def edg (n : ℕ) (i : Fin n) : (cst A).segalTarget n ⟶ A :=
  Multiequalizer.ι ((cst A).spineIndex n) (Sum.inr i)

theorem edg_eq_castSucc (n : ℕ) (i : Fin n) : edg A n i = vtx A n i.castSucc :=
  (Category.comp_id (edg A n i)).symm.trans
    ((Multiequalizer.condition ((cst A).spineIndex n) (Sum.inl i)).trans
      (Category.comp_id (vtx A n i.castSucc)))

theorem edg_eq_succ (n : ℕ) (i : Fin n) : edg A n i = vtx A n i.succ :=
  (Category.comp_id (edg A n i)).symm.trans
    ((Multiequalizer.condition ((cst A).spineIndex n) (Sum.inr i)).trans
      (Category.comp_id (vtx A n i.succ)))

theorem vtx_eq (n : ℕ) (j : Fin (n + 1)) : vtx A n j = vtx A n 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← edg_eq_succ, edg_eq_castSucc, ih]

theorem edg_eq (n : ℕ) (i : Fin n) : edg A n i = vtx A n 0 := by
  rw [edg_eq_castSucc, vtx_eq]

theorem segalMap_vtx (n : ℕ) (j : Fin (n + 1)) : (cst A).segalMap n ≫ vtx A n j = 𝟙 A := by
  unfold SimplicialObject.segalMap vtx
  exact Multiequalizer.lift_ι ((cst A).spineIndex n) _ _ _ (Sum.inl j)

theorem segalMap_edg (n : ℕ) (i : Fin n) : (cst A).segalMap n ≫ edg A n i = 𝟙 A := by
  unfold SimplicialObject.segalMap edg
  exact Multiequalizer.lift_ι ((cst A).spineIndex n) _ _ _ (Sum.inr i)

theorem vtx_segalMap (n : ℕ) : vtx A n 0 ≫ (cst A).segalMap n = 𝟙 _ := by
  apply Multiequalizer.hom_ext
  rintro (j | i)
  · show (vtx A n 0 ≫ (cst A).segalMap n) ≫ vtx A n j = 𝟙 _ ≫ vtx A n j
    rw [Category.assoc, segalMap_vtx, Category.comp_id, Category.id_comp]
    exact (vtx_eq A n j).symm
  · show (vtx A n 0 ≫ (cst A).segalMap n) ≫ edg A n i = 𝟙 _ ≫ edg A n i
    rw [Category.assoc, segalMap_edg, Category.comp_id, Category.id_comp]
    exact (edg_eq A n i).symm

noncomputable def segalIso (n : ℕ) : A ≅ (cst A).segalTarget n where
  hom := (cst A).segalMap n
  inv := vtx A n 0
  hom_inv_id := segalMap_vtx A n 0
  inv_hom_id := vtx_segalMap A n

theorem cst_segal : ∀ n, DeltaGenerated.weakHomotopyEquivalences ((cst A).segalMap n) :=
  fun n => whe_of_iso (segalIso A n)

end Segal

section Special

def del (l : ℕ) (i : Fin l) : @Quiver.Hom Gam _ (l : ℕ) (1 : ℕ) :=
  InducedCategory.homMk ⟨fun x => x.bind fun j => if j = i then some 0 else none, rfl⟩

theorem gMapFun_del (l : ℕ) (i : Fin l) (a : Fin l → ℕ) (x : Fin 1) :
    gMapFun (fun x : Option (Fin l) => x.bind fun j => if j = i then some (0 : Fin 1) else none)
      a x = a i := by
  simp only [gMapFun, Option.bind_some]
  rw [Finset.sum_eq_single i]
  · simp [Subsingleton.elim x 0]
  · intro j _ hj
    simp [hj]
  · simp

def ev {X : DeltaGenerated.{0}} {l : ℕ} (φ : X ⟶ G.obj (l : ℕ)) (w : X) : Fin l → ℕ :=
  φ.hom.hom w

def fanG (l : ℕ) : Fan (fun _ : Fin l => G.obj (1 : ℕ)) :=
  Fan.mk (G.obj (l : ℕ)) (fun i => G.map (del l i))

def fanLift (l : ℕ) (s : Fan (fun _ : Fin l => G.obj (1 : ℕ))) : s.pt ⟶ G.obj (l : ℕ) :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun w j => ev (l := 1) (s.proj j) w 0,
    continuous_pi fun j => (continuous_apply 0).comp (s.proj j).hom.hom.continuous⟩)

def fanGIsLimit (l : ℕ) : IsLimit (fanG l) :=
  Fan.IsLimit.mk _ (fanLift l)
    (fun s j => by
      apply ObjectProperty.hom_ext
      ext w
      funext x
      obtain rfl : x = 0 := Subsingleton.elim _ _
      exact gMapFun_del l j (fun j => ev (l := 1) (s.proj j) w 0) 0)
    (fun s m hm => by
      apply ObjectProperty.hom_ext
      ext w
      funext j
      have h1 : ev (l := 1) (m ≫ (fanG l).proj j) w 0 = ev (l := 1) (s.proj j) w 0 :=
        congrArg (fun φ : s.pt ⟶ G.obj (1 : ℕ) => ev (l := 1) φ w 0) (hm j)
      exact (gMapFun_del l j (ev (l := l) m w) 0).symm.trans h1)

noncomputable def specialIso (l : ℕ) : G.obj (l : ℕ) ≅ ∏ᶜ fun _ : Fin l => G.obj (1 : ℕ) :=
  (fanGIsLimit l).conePointUniqueUpToIso (limit.isLimit _)

theorem special_whe (l : ℕ) :
    DeltaGenerated.weakHomotopyEquivalences (Pi.lift fun i : Fin l => G.map (del l i)) :=
  whe_of_iso (specialIso l)

theorem fold_eq (a : Fin 2 → ℕ) :
    gMapFun (fun x : Option (Fin 2) => x.bind fun _ => some (0 : Fin 1)) a 0 =
      gMapFun (fun x : Option (Fin 2) => x.bind fun j =>
        if j = 0 then some (0 : Fin 1) else none) a 0 +
      gMapFun (fun x : Option (Fin 2) => x.bind fun j =>
        if j = 1 then some (0 : Fin 1) else none) a 0 := by
  simp [gMapFun, Fin.sum_univ_two]

end Special

noncomputable def S : CategoryTheory.SpecialSegalGammaObject.{0} 1 where
  toGamma := G ⋙ Functor.const (Fin 1 → SimplexCategoryᵒᵖ)
  satisfiesStrictSegal := fun l _ _ => cst_segal (G.obj l)
  globular := fun l _ _ _ => whe_of_iso (Iso.refl (G.obj l))
  special_zero := fun _ => whe_of_inverse _
    (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => Fin.elim0, continuous_const⟩))
    (fun _ => Subsingleton.elim (α := Fin 0 → ℕ) _ _) (fun _ => rfl)
  special := fun l _ => special_whe l

end Sol

theorem solution : GivenExample.target := by
  refine ⟨Sol.S, fun _ => Equiv.funUnique (Fin 1) ℕ, ?_, ?_, ?_⟩
  · intro l k
    exact inferInstanceAs (DiscreteTopology (Fin l → ℕ))
  · intro k k' θ a
    rfl
  · intro k a
    exact Sol.fold_eq a

end GivenExample

end Given_0d331bf4

namespace AliasAgreement.StableBordism

theorem stableBordism_agreement {n d : ℕ} (D : Bordism.StableParameters.{u} n d)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    (∀ x : ToType ((Bordism.StableParameters.bordism D).obj k), ∃ (p : ℕ)
      (y : ToType ((Bordism.bordism (D.params p)).obj k)),
        ConcreteCategory.hom ((colimit.ι (Functor.ofSequence D.connect ⋙
          (Functor.whiskeringRight _ _ _).obj DeltaGenerated.deltaGeneratedToTop) p).app k) y =
          x) ∧
    ∀ (p : ℕ) (y : ToType ((Bordism.bordism (D.params p)).obj k)),
      ConcreteCategory.hom ((colimit.ι (Functor.ofSequence D.connect ⋙
          (Functor.whiskeringRight _ _ _).obj DeltaGenerated.deltaGeneratedToTop) (p + 1)).app k)
          (ConcreteCategory.hom ((D.connect p).app k) y) =
        ConcreteCategory.hom ((colimit.ι (Functor.ofSequence D.connect ⋙
          (Functor.whiskeringRight _ _ _).obj DeltaGenerated.deltaGeneratedToTop) p).app k) y := by
  let G := Functor.ofSequence D.connect ⋙
    (Functor.whiskeringRight _ _ _).obj DeltaGenerated.deltaGeneratedToTop
  refine ⟨fun x => ?_, fun p y => ?_⟩
  · let e := colimitObjIsoColimitCompEvaluation G k
    obtain ⟨p, y, hy⟩ := Concrete.colimit_exists_rep (G ⋙ (evaluation _ _).obj k)
      (ConcreteCategory.hom e.hom x)
    refine ⟨p, y, (ConcreteCategory.bijective_of_isIso e.hom).1 ?_⟩
    rw [← hy, ← ConcreteCategory.comp_apply, colimitObjIsoColimitCompEvaluation_ι_app_hom]
  · have hw := colimit.w G (homOfLE (Nat.le_succ p))
    simp only [G, Functor.comp_map, Functor.ofSequence_map_homOfLE_succ] at hw
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hw k) y

end AliasAgreement.StableBordism

section TestRows

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace CobordismHypothesisTests

open BlackboardPlaneModel

def originGerm : Bordism.FramedSurfaceGerm.{0} where
  S := EuclideanSpace ℝ (Fin 2)
  framing := blackboardFraming
  line := axis
  line_mem := axis_mem
  core := {0}
  isCompact_core := isCompact_singleton
  core_subset_line := singleton_subset_iff.2 zero_mem_axis
  finite_frontier := finite_frontier_singleton 0
  finite_or_regularClosed := Or.inl (finite_singleton 0)

def unitPointGerm : Bordism.FramedSurfaceGerm.{0} where
  S := EuclideanSpace ℝ (Fin 2)
  framing := blackboardFraming
  line := axis
  line_mem := axis_mem
  core := {unitPoint}
  isCompact_core := isCompact_singleton
  core_subset_line := singleton_subset_iff.2 unitPoint_mem_axis
  finite_frontier := finite_frontier_singleton unitPoint
  finite_or_regularClosed := Or.inl (finite_singleton unitPoint)

def unitArcGerm : Bordism.FramedSurfaceGerm.{0} where
  S := EuclideanSpace ℝ (Fin 2)
  framing := blackboardFraming
  line := axis
  line_mem := axis_mem
  core := arc
  isCompact_core := isCompact_arc
  core_subset_line := arc_subset_axis
  finite_frontier := finite_frontier_arc
  finite_or_regularClosed := Or.inr regularClosed_arc

theorem germEquiv_originGerm_unitPointGerm_not_unitArcGerm :
    originGerm.GermEquiv unitPointGerm ∧ ¬ originGerm.GermEquiv unitArcGerm := by
  refine ⟨⟨univ, isOpen_univ, subset_univ _, shift, contMDiff_shift.contMDiffOn,
    shift_injective.injOn, isOpen_image_shift, ?_, image_shift_axis, fun x _ v => ?_⟩, ?_⟩
  · exact (image_singleton (f := shift) (a := (0 : EuclideanSpace ℝ (Fin 2)))).trans
      (congrArg _ (zero_add unitPoint))
  · exact (blackboardFraming_apply (shift x) _).trans
      ((mfderiv_shift x v).trans (blackboardFraming_apply x v).symm)
  · rintro ⟨U, -, hcore, f, -, -, -, himg, -⟩
    have hfin : (f '' originGerm.core).Finite :=
      (finite_singleton (0 : EuclideanSpace ℝ (Fin 2))).image f
    rw [himg] at hfin
    exact not_finite_arc hfin

theorem germ_mk_originGerm_ne_unitArcGerm :
    Bordism.FramedSurfaceGerm.Germ.mk originGerm ≠
      Bordism.FramedSurfaceGerm.Germ.mk unitArcGerm := by
  intro h
  have h' : Relation.EqvGen Bordism.FramedSurfaceGerm.GermEquiv originGerm unitArcGerm :=
    Quot.eqvGen_exact h
  have key : ∀ a b : Bordism.FramedSurfaceGerm.{0},
      Relation.EqvGen Bordism.FramedSurfaceGerm.GermEquiv a b →
        (a.core.Finite ↔ b.core.Finite) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      obtain ⟨U, -, hcore, f, -, hinj, -, himg, -⟩ := hxy
      rw [← himg]
      exact ⟨fun hx => hx.image f, fun hy => Set.Finite.of_finite_image hy (hinj.mono hcore)⟩
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact not_finite_arc ((key _ _ h').1 (finite_singleton (0 : EuclideanSpace ℝ (Fin 2))))

theorem germ_mk_originGerm_eq_unitPointGerm_ne_arc :
    Bordism.FramedSurfaceGerm.Germ.mk originGerm =
        Bordism.FramedSurfaceGerm.Germ.mk unitPointGerm ∧
      Bordism.FramedSurfaceGerm.Germ.mk originGerm ≠
        Bordism.FramedSurfaceGerm.Germ.mk unitArcGerm :=
  ⟨Bordism.FramedSurfaceGerm.Germ.mk_eq_mk
      germEquiv_originGerm_unitPointGerm_not_unitArcGerm.1,
    germ_mk_originGerm_ne_unitArcGerm⟩

def positivePointOrigin : ProductIntervalModel.pointPlus := (0 : EuclideanSpace ℝ (Fin 0))

theorem coorientation_productInterval_ends :
    (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
        TangentSpace (𝓑 0) (ProductIntervalModel.productInterval.inclIn positivePointOrigin)) ∈
        ProductIntervalModel.productInterval.coorientation
          (ProductIntervalModel.productInterval.inclIn positivePointOrigin) ∧
      (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
        TangentSpace (𝓑 0) (ProductIntervalModel.productInterval.inclOut positivePointOrigin)) ∉
        ProductIntervalModel.productInterval.coorientation
          (ProductIntervalModel.productInterval.inclOut positivePointOrigin) ∧
      (((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) :
        TangentSpace (𝓑 0) (ProductIntervalModel.productInterval.inclOut positivePointOrigin)) ∈
        ProductIntervalModel.productInterval.coorientation
          (ProductIntervalModel.productInterval.inclOut positivePointOrigin) := by
  have hout : ProductIntervalModel.productInterval.inclOut positivePointOrigin ∉
      range ProductIntervalModel.productInterval.inclIn := fun h =>
    Set.disjoint_left.1 ProductIntervalModel.productInterval.disjoint_range h ⟨_, rfl⟩
  unfold ClosedOrientedManifold.Cobordism.coorientation
  rw [if_pos (mem_range_self _), if_neg hout, if_pos (mem_range_self _)]
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) < WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
    simp
  · show ¬ (WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 0)
    simp
  · show WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 < 0
    simp

end CobordismHypothesisTests

end TestRows

section ExplicitObjects

open CategoryTheory Opposite Simplicial

namespace Bordism.StableParameters

theorem nonempty_cobordismCategory_equiv_explicit {d : ℕ} (D : StableParameters.{u} 1 d)
    (C : Cat.{u, u})
    (hC : C = SSet.hoFunctor.obj (Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj
      (Functor.pi' (fun _ => 𝟭 SimplexCategoryᵒᵖ) ⋙ D.bordism ⋙
        DeltaGenerated.deltaGeneratedToTop ⋙ TopCat.toSSet))) :
    Nonempty (C ≃ DeltaGenerated.deltaGeneratedToTop.obj (D.bordism.obj fun _ => op ⦋0⦌)) := by
  subst hC
  exact ⟨(SSet.hoFunctor.obj.equiv _).trans TopCat.toSSetObj₀Equiv⟩

theorem nonempty_cobordismCategory_equiv_of_explicit {d : ℕ} (D : StableParameters.{u} 1 d) :
    Nonempty (D.cobordismCategory ≃
      DeltaGenerated.deltaGeneratedToTop.obj (D.bordism.obj fun _ => op ⦋0⦌)) :=
  nonempty_cobordismCategory_equiv_explicit D D.cobordismCategory rfl

end Bordism.StableParameters

end ExplicitObjects

end
