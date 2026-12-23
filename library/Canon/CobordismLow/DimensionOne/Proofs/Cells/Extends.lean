import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Target
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Extending over good data

Fix a property of the vertices of the maps out of a base subdiagram into a diagram.  An inclusion
of subdiagrams above the base extends when maps of the smaller one extend to the larger one,
uniquely up to contractible choice, over vertices whose restriction to the base has the property.
Local inclusions into a target extend, and extensions compose, pass to countable unions and are
read off on the cells of an attachment.

## Main definitions

* `CobordismLow.DimensionOne.ExtendsOn`: the extension property.
* `CobordismLow.DimensionOne.CellExtendsOn`: its hypothesis on an attached cell.
* `CobordismLow.DimensionOne.goodMaps`, `restrictGood`: the maps out of the base with good
  vertices, and restriction to them.

## Main results

* `CobordismLow.DimensionOne.ExtendsOn.of_isLocal`, `ExtendsOn.trans`, `ExtendsOn.iUnion`,
  `ExtendsOn.of_attach`, `CellExtendsOn.sigma`, `isWeakEquivalence_restrictGood`.
-/

open CategoryTheory MonoidalClosed Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {F G : Diagram} {base : Sub F}

/-- The restrictions to the base of the vertices of a simplicial set of maps have the property. -/
def GoodVertices (P : (mapSpace base.toDiagram G) _⦋0⦌ → Prop) {s : Sub F} (h₀ : base ≤ s)
    {B : SSet.{0}} (v : B ⟶ mapSpace s.toDiagram G) : Prop :=
  ∀ b : B _⦋0⦌, P ((mapSpace.precomp (Sub.homOfLE h₀) G).app _ (v.app _ b))

/-- Maps of the smaller subdiagram extend over the larger one, uniquely up to contractible choice,
over vertices which restrict on the base to vertices with the property. -/
def ExtendsOn (P : (mapSpace base.toDiagram G) _⦋0⦌ → Prop) {s t : Sub F} (h₀ : base ≤ s)
    (h : s ≤ t) : Prop :=
  ∀ ⦃A B : SSet.{0}⦄ (i : A ⟶ B) [Mono i] (u : A ⟶ mapSpace t.toDiagram G)
    (v : B ⟶ mapSpace s.toDiagram G), u ≫ mapSpace.precomp (Sub.homOfLE h) G = i ≫ v →
    GoodVertices P h₀ v →
    ∃ w : B ⟶ mapSpace t.toDiagram G, i ≫ w = u ∧ w ≫ mapSpace.precomp (Sub.homOfLE h) G = v

/-- A cell with a map of its old part into a subdiagram extends over the good maps of that
subdiagram. -/
def CellExtendsOn (P : (mapSpace base.toDiagram G) _⦋0⦌ → Prop) {s : Sub F} (h₀ : base ≤ s)
    {X : Diagram} (Z : Sub X) (a : Z.toDiagram ⟶ s.toDiagram) : Prop :=
  ∀ ⦃A B : SSet.{0}⦄ (i : A ⟶ B) [Mono i] (u : A ⟶ mapSpace X G)
    (v : B ⟶ mapSpace s.toDiagram G),
    u ≫ mapSpace.precomp Z.ι G = i ≫ v ≫ mapSpace.precomp a G → GoodVertices P h₀ v →
    ∃ w : B ⟶ mapSpace X G,
      i ≫ w = u ∧ w ≫ mapSpace.precomp Z.ι G = v ≫ mapSpace.precomp a G

variable {P : (mapSpace base.toDiagram G) _⦋0⦌ → Prop}

/-- Local inclusions into a target extend. -/
theorem ExtendsOn.of_isLocal (hG : IsTarget G) {s t : Sub F} (h₀ : base ≤ s) {h : s ≤ t}
    (hl : IsLocal (Sub.homOfLE h)) : ExtendsOn P h₀ h := by
  intro A B i _ u v w _
  have := hG.rlp (Sub.homOfLE h) hl i (inferInstanceAs (Mono i))
  exact ⟨(CommSq.mk w).lift, (CommSq.mk w).fac_left, (CommSq.mk w).fac_right⟩

/-- Good vertices stay good on restriction. -/
theorem GoodVertices.restrict {s t : Sub F} {h₀ : base ≤ s} {h : s ≤ t} {B : SSet.{0}}
    {w : B ⟶ mapSpace t.toDiagram G} {v : B ⟶ mapSpace s.toDiagram G}
    (e : w ≫ mapSpace.precomp (Sub.homOfLE h) G = v) (hv : GoodVertices P h₀ v) :
    GoodVertices P (h₀.trans h) w := fun b => by
  rw [← Sub.homOfLE_comp h₀ h, Canon.mapSpace.precomp_comp]
  have := hv b
  rw [← e] at this
  exact this

/-- Extensions compose. -/
theorem ExtendsOn.trans {r s t : Sub F} {h₀ : base ≤ r} {h : r ≤ s} {h' : s ≤ t}
    (hrs : ExtendsOn P h₀ h) (hst : ExtendsOn P (h₀.trans h) h') :
    ExtendsOn P h₀ (h.trans h') := by
  intro A B i _ u v e hv
  have e' : (u ≫ mapSpace.precomp (Sub.homOfLE h') G) ≫ mapSpace.precomp (Sub.homOfLE h) G =
      i ≫ v := by
    rw [Category.assoc, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp, e]
  obtain ⟨w, hw₁, hw₂⟩ := hrs i _ v e' hv
  obtain ⟨w', hw₁', hw₂'⟩ := hst i u w hw₁.symm (GoodVertices.restrict hw₂ hv)
  refine ⟨w', hw₁', ?_⟩
  rw [← Sub.homOfLE_comp h h', Canon.mapSpace.precomp_comp, ← Category.assoc, hw₂', hw₂]

/-- A subdiagram is contained in the union of a chain starting with it. -/
theorem le_iUnion (s : ℕ → Sub F) (n : ℕ) : s n ≤ Sub.iUnion s :=
  fun _ _ _ hz => ⟨n, hz⟩

/-- Compatible maps on the subdiagrams of a chain glue to one on the union. -/
theorem exists_hom_iUnion (s : ℕ → Sub F) (hle : ∀ n, s n ≤ s (n + 1)) {A : Diagram}
    (w : ∀ n, (s n).toDiagram ⟶ A) (hw : ∀ n, Sub.homOfLE (hle n) ≫ w (n + 1) = w n) :
    ∃ L : (Sub.iUnion s).toDiagram ⟶ A, ∀ n, Sub.homOfLE (le_iUnion s n) ≫ L = w n := by
  have hmono : ∀ {m n}, m ≤ n → s m ≤ s n := fun h => monotone_nat_of_le_succ hle h
  have hcompat : ∀ m n (hmn : m ≤ n), Sub.homOfLE (hmono hmn) ≫ w n = w m := by
    intro m n hmn
    induction hmn with
    | refl => rfl
    | @step n hmn ih =>
      rw [← Sub.homOfLE_comp (hmono hmn) (hle n), Category.assoc, hw n, ih]
  have hagree : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} {z : (F.obj d).obj l} (m n : ℕ)
      (hm : (s m).Mem z) (hn : (s n).Mem z),
      ((w m).app d).app l ⟨z, hm⟩ = ((w n).app d).app l ⟨z, hn⟩ := by
    intro d l z m n hm hn
    rcases le_total m n with h | h
    · rw [← hcompat m n h]
      rfl
    · rw [← hcompat n m h]
      rfl
  let L : (Sub.iUnion s).toDiagram ⟶ A :=
    { app := fun d ↦
        { app := fun l ↦ ↾fun z ↦ ((w z.2.choose).app d).app l ⟨z.1, z.2.choose_spec⟩
          naturality := fun l l' f ↦ by
            ext z
            refine (hagree _ z.2.choose _ ((s z.2.choose).mem_map f z.2.choose_spec)).trans ?_
            exact NatTrans.naturality_apply ((w z.2.choose).app d) f ⟨z.1, z.2.choose_spec⟩ }
      naturality := fun d d' a ↦ by
        ext l z
        refine (hagree _ z.2.choose _ ((s z.2.choose).mem_app a z.2.choose_spec)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ((w z.2.choose).naturality a) l)
          ⟨z.1, z.2.choose_spec⟩ }
  refine ⟨L, fun n ↦ ?_⟩
  ext d l z
  exact hagree _ n _ z.2

/-- Maps out of a union are determined on the chain. -/
theorem iUnion_hom_ext (s : ℕ → Sub F) {A : Diagram} {f g : (Sub.iUnion s).toDiagram ⟶ A}
    (h : ∀ n, Sub.homOfLE (le_iUnion s n) ≫ f = Sub.homOfLE (le_iUnion s n) ≫ g) : f = g := by
  ext d l ⟨z, hz⟩
  obtain ⟨n, hn⟩ := hz
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h n) d) l) ⟨z, hn⟩

/-- Extensions pass to countable unions. -/
theorem ExtendsOn.iUnion (s : ℕ → Sub F) (hle : ∀ n, s n ≤ s (n + 1)) (h₀ : ∀ n, base ≤ s n)
    (h : ∀ n, ExtendsOn P (h₀ n) (hle n)) : ExtendsOn P (h₀ 0) (le_iUnion s 0) := by
  intro A B i _ u v e hv
  let W := fun n => {w : B ⟶ mapSpace (s n).toDiagram G //
    i ≫ w = u ≫ mapSpace.precomp (Sub.homOfLE (le_iUnion s n)) G ∧ GoodVertices P (h₀ n) w}
  have hstep : ∀ n, ∀ w : W n, ∃ w' : W (n + 1),
      w'.1 ≫ mapSpace.precomp (Sub.homOfLE (hle n)) G = w.1 := fun n w => by
    obtain ⟨w', h₁, h₂⟩ :=
      h n i (u ≫ mapSpace.precomp (Sub.homOfLE (le_iUnion s (n + 1))) G) w.1 (by
        rw [Category.assoc, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp, w.2.1]) w.2.2
    exact ⟨⟨w', h₁, GoodVertices.restrict h₂ w.2.2⟩, h₂⟩
  choose next hnext using hstep
  let w : ∀ n, W n := fun n => Nat.rec ⟨v, e.symm, hv⟩ next n
  obtain ⟨L, hL⟩ := exists_hom_iUnion s hle (fun n => Canon.mapSpace.cotensorEquiv B (w n).1)
    fun n => by
      rw [← Canon.mapSpace.cotensorEquiv_precomp]
      exact congrArg _ (hnext n (w n))
  have hres : ∀ n, (Canon.mapSpace.cotensorEquiv B).symm L ≫
      mapSpace.precomp (Sub.homOfLE (le_iUnion s n)) G = (w n).1 := fun n =>
    (Canon.mapSpace.cotensorEquiv B).injective (by
      rw [Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply, hL n])
  refine ⟨(Canon.mapSpace.cotensorEquiv B).symm L,
    (Canon.mapSpace.cotensorEquiv A).injective (iUnion_hom_ext s fun n => ?_), hres 0⟩
  rw [← Canon.mapSpace.cotensorEquiv_precomp, ← Canon.mapSpace.cotensorEquiv_precomp,
    Category.assoc, hres n, (w n).2.1]

/-- An attachment extends when its cell does. -/
theorem ExtendsOn.of_attach {s t : Sub F} {h₀ : base ≤ s} {h : s ≤ t} {X : Diagram} {Z : Sub X}
    {a : Z.toDiagram ⟶ s.toDiagram} {b : X ⟶ t.toDiagram}
    (sq : IsPushout a Z.ι (Sub.homOfLE h) b) (hc : CellExtendsOn P h₀ Z a) :
    ExtendsOn P h₀ h := by
  intro A B i _ u v e hv
  have pb := Canon.mapSpace.isPullback_precomp sq G
  obtain ⟨w, hw₁, hw₂⟩ := hc i (u ≫ mapSpace.precomp b G) v (by
    rw [Category.assoc, ← pb.w, reassoc_of% e]) hv
  refine ⟨pb.lift v w hw₂.symm, pb.hom_ext ?_ ?_, pb.lift_fst _ _ _⟩
  · rw [Category.assoc, pb.lift_fst, e]
  · rw [Category.assoc, pb.lift_snd, hw₁]

/-- The part of a cell on one summand, mapped to the old part of the cell. -/
def sigmaPart {ι : Type} {X : ι → Diagram} (Z : Sub (sigmaDiagram X)) (i : ι) :
    (Sub.preimage (sigmaι i) Z).toDiagram ⟶ Z.toDiagram :=
  Sub.lift ((Sub.preimage (sigmaι i) Z).ι ≫ sigmaι i) Z fun z => z.2

/-- A cell which is a sum extends when each summand does. -/
theorem CellExtendsOn.sigma {ι : Type} {X : ι → Diagram} {s : Sub F} {h₀ : base ≤ s}
    (Z : Sub (sigmaDiagram X)) (a : Z.toDiagram ⟶ s.toDiagram)
    (h : ∀ j, CellExtendsOn P h₀ (Sub.preimage (sigmaι j) Z) (sigmaPart Z j ≫ a)) :
    CellExtendsOn P h₀ Z a := by
  intro A B i _ u v e hv
  have hsq : ∀ j, sigmaPart Z j ≫ Z.ι = (Sub.preimage (sigmaι j) Z).ι ≫ sigmaι j := fun _ => rfl
  choose w hw₁ hw₂ using fun j => h j i (u ≫ mapSpace.precomp (sigmaι j) G) v (by
    rw [Category.assoc, ← Canon.mapSpace.precomp_comp, ← hsq, Canon.mapSpace.precomp_comp,
      reassoc_of% e, ← Canon.mapSpace.precomp_comp]) hv
  let L := sigmaDesc fun j => Canon.mapSpace.cotensorEquiv B (w j)
  refine ⟨(Canon.mapSpace.cotensorEquiv B).symm L,
    (Canon.mapSpace.cotensorEquiv A).injective (sigma_hom_ext fun j => ?_),
    (Canon.mapSpace.cotensorEquiv B).injective ?_⟩
  · rw [Canon.mapSpace.cotensorEquiv_comp, Equiv.apply_symm_apply,
      ← Canon.mapSpace.cotensorEquiv_precomp, ← hw₁ j, Canon.mapSpace.cotensorEquiv_comp,
      ← Category.assoc]
    rfl
  · rw [Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply]
    ext d l ⟨⟨j, z⟩, hz⟩
    have := congrArg (Canon.mapSpace.cotensorEquiv B) (hw₂ j)
    rw [Canon.mapSpace.cotensorEquiv_precomp, Canon.mapSpace.precomp_comp, ← Category.assoc v,
      Canon.mapSpace.cotensorEquiv_precomp] at this
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app this d) l) ⟨z, hz⟩

variable (P) in
/-- The maps out of the base all of whose vertices have the property. -/
def goodMaps : (mapSpace base.toDiagram G).Subcomplex :=
  SSet.fullSubcomplex_o _ P

/-- Restriction to the base of the maps out of the whole diagram, when all of them are good. -/
noncomputable def restrictGood
    (hgood : ∀ z : (mapSpace F G) _⦋0⦌, P ((mapSpace.precomp base.ι G).app _ z)) :
    mapSpace F G ⟶ (goodMaps P : SSet.{0}) :=
  SSet.Subcomplex.lift (mapSpace.precomp base.ι G) (by
    rintro L _ ⟨z, rfl⟩ j
    rw [← NatTrans.naturality_apply]
    exact hgood _)

/-- If the base extends to the whole diagram and every map out of it is good, restriction to the
good maps out of the base is a weak equivalence. -/
theorem isWeakEquivalence_restrictGood {h : base ≤ Sub.full F} (he : ExtendsOn P le_rfl h)
    (hgood : ∀ z : (mapSpace F G) _⦋0⦌, P ((mapSpace.precomp base.ι G).app _ z)) :
    Canon.IsWeakEquivalence (restrictGood hgood) := by
  refine Canon.IsWeakEquivalence.of_rlp fun A B i hi => ⟨fun {u v} sq => ?_⟩
  have : Mono i := hi
  have e : (u ≫ mapSpace.precomp (Sub.full F).ι G) ≫ mapSpace.precomp (Sub.homOfLE h) G =
      i ≫ v ≫ (goodMaps P).ι := by
    rw [Category.assoc, ← Canon.mapSpace.precomp_comp, ← Category.assoc i, ← sq.w]
    rfl
  obtain ⟨w, hw₁, hw₂⟩ := he i (u ≫ mapSpace.precomp (Sub.full F).ι G) (v ≫ (goodMaps P).ι) e
    fun b => by
      have h' : P ((mapSpace base.toDiagram G).map _ (v.app _ b).1) := (v.app _ b).2 0
      rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id,
        Functor.map_id_apply] at h'
      exact h'
  have := Sub.isIso_ι_full F
  refine CommSq.HasLift.mk' ⟨w ≫ mapSpace.precomp (inv (Sub.full F).ι) G, ?_, ?_⟩
  · rw [reassoc_of% hw₁, ← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id,
      Canon.mapSpace.precomp_id, Category.comp_id]
  · rw [← cancel_mono (goodMaps P).ι, ← hw₂, Category.assoc, Category.assoc]
    refine congrArg (w ≫ ·) ?_
    change mapSpace.precomp (inv (Sub.full F).ι) G ≫ mapSpace.precomp base.ι G = _
    rw [← Canon.mapSpace.precomp_comp, ← Sub.homOfLE_ι h, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]

end CobordismLow.DimensionOne
