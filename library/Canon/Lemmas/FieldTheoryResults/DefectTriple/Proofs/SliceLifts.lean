/-
Parts of slices along maps of coherent nerves into operadic nerves.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Transformation
import Canon.HomologyTheories.Proofs.Model.CoherentNerveFullyFaithful
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.InfinityCat.OperadicNerveMemberSimplexSum
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.ConnectedValues
import Canon.Lemmas.FieldTheoryResults.DefectTriple.VertexLifts

/-!
# Trivial fibrations between parts of slices

Let a simplicial functor to the families over `⟨k⟩` be injective on the simplices of mapping
objects.  Over an object `A` its map of parts of slices is a trivial fibration as soon as
morphisms into the image of `A` lift, and continuous families of morphisms between images lift
when, composed into the image of `A`, they are connected to the images of given morphisms to `A`.

See more: Lurie, *Higher topos theory*, Proposition 1.1.5.10.

## Main results

* `FieldTheoryResults.DefectTriple.sliceLift`
* `FieldTheoryResults.DefectTriple.trivialFibrations_sliceLift`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat
open CategoryTheory.SimplicialNerve.HornFilling (pt)
open SSet.coneSlice (value castHom castHom_heq point)
open SSet.overVertex (forget mapTo extendLast extendLast_castSucc extendLast_last)

noncomputable section

namespace FieldTheoryResults.DefectTriple

open OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D]
  (G : EnrichedFunctor SSet.{u} D (Fam U hC)) {k : ℕ}
  (hG : Subcomplex.range (CoherentNerve.mapOfEnriched G) ≤ fibre (proj U hC) (NFin.pt.{u + 1} k))

/-- The map of a simplicial functor to the families over `⟨k⟩`. -/
def toFibre : SimplicialNerve D ⟶ (fibre (proj U hC) (NFin.pt.{u + 1} k) : SSet.{u + 1}) :=
  Subcomplex.lift (CoherentNerve.mapOfEnriched G) hG

variable (P : (OperadicNerve U hC) _⦋0⦌ → Prop) (a : (SimplicialNerve D) _⦋0⦌)

/-- The simplices ending at a vertex whose other vertices go to those with a property. -/
abbrev partOver : (SSet.overVertex a).Subcomplex :=
  ((SimplicialNerve D).fullSubcomplex_o fun v =>
    P ((CoherentNerve.mapOfEnriched G).app _ v)).preimage (forget a)

/-- The map of parts of slices. -/
def sliceLift : (partOver G P a : SSet.{u + 1}) ⟶
    (((((OperadicNerve U hC).fullSubcomplex_o P).preimage
      (fibre (proj U hC) (NFin.pt.{u + 1} k)).ι).preimage
        (forget ((toFibre G hG).app _ a))) : SSet.{u + 1}) :=
  Subcomplex.lift ((partOver G P a).ι ≫ mapTo (toFibre G hG) a) (by
    rintro m - ⟨σ, rfl⟩ i
    refine (congrArg P ?_).mp (σ.2 i)
    rw [NatTrans.naturality_apply]
    refine congrArg ((OperadicNerve U hC).map _) ?_
    exact (congrArg Subtype.val (ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.overVertex.mapTo_forget (toFibre G hG) a) m) σ.1)).symm)

omit hG in
/-- A vertex of an operadic nerve is that of its object. -/
theorem eq_ofNerve_point (v : (OperadicNerve U hC) _⦋0⦌) : v = vertex (point v) :=
  (vertex_family v).symm

variable {G hG P a}

omit hG in
/-- An edge over `⟨k⟩` is that of a morphism over the identity into its end. -/
theorem exists_hom_of_mem_fibre {T : (OperadicNerve U hC) _⦋1⦌}
    (hT : T ∈ (fibre (proj U hC) (NFin.pt.{u + 1} k)).obj (op ⦋1⦌)) {Y : Fam U hC}
    (hY : T.obj (pt (1 : Fin 2)) = Y) :
    ∃ (Z : Fam U hC) (f : Z ⟶ Y), T = edge f ∧ T.obj (pt (0 : Fin 2)) = Z ∧
      ∃ h : Z.1 = Y.1, ∀ i, Fam.Hom.index f i = some (Fin.cast h i) := by
  have h := isOver_of_mem_ofSimplex hT
  let p := CoherentNerve.edgePath (ULift.up.{u} (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)
  have hk : (T.obj (pt (0 : Fin 2))).1 = (T.obj (pt (1 : Fin 2))).1 :=
    (h.card ⟨0⟩).trans (h.card ⟨1⟩).symm
  have hi : ∀ i, Fam.Hom.index ((CoherentNerve.underlying T).map p) i =
      some (Fin.cast hk i) := fun i => by
    refine (congrArg (fun e => Fam.Hom.index e i)
      ((CoherentNerve.underlying_map T p).trans (Fam.homEquiv'_symm_eq _))).trans ?_
    exact h.index ⟨0⟩ ⟨1⟩ (op ⦋0⦌) (homEquiv' _ _ p) default i
  subst hY
  exact ⟨_, (CoherentNerve.underlying T).map p, CoherentNerve.eq_ofOrderFunctor_mk₁ T, rfl,
    hk, hi⟩

variable (G hG P a) in
/-- Morphisms into the image of the vertex lift. -/
def LiftsInto : Prop :=
  ∀ (Z : Fam U hC) (f : Z ⟶ G.obj (point a)),
    (∃ h : Z.1 = (G.obj (point a)).1, ∀ i, Fam.Hom.index f i = some (Fin.cast h i)) →
    P (vertex Z) → ∃ (X : D) (g : X ⟶ point a),
      ComposableArrows.mk₁ ((CoherentNerve.underlying G).map g) = ComposableArrows.mk₁ f

variable (G a) in
/-- Continuous families of morphisms over identities between images lift when they are connected
to given morphisms into the image of the vertex. -/
def LiftsBetween : Prop :=
  ∀ (X Y : D) (g : (sHom X (point a)).obj (op ⦋0⦌)) (h : (sHom Y (point a)).obj (op ⦋0⦌))
    (L : SimplexCategoryᵒᵖ) (w : (sHom (G.obj X) (G.obj Y)).obj L),
    (∃ e : (G.obj X).1 = (G.obj Y).1, ∀ t i,
      Fam.Hom.index (Fam.simplexMap w t) i = some (Fin.cast e i)) →
    (∀ t (W : Set (G.obj X ⟶ G.obj (point a))), IsClopen W →
      Fam.simplexMap ((G.map X (point a)).app _ g) default ∈ W →
        Fam.simplexMap w t ≫ Fam.simplexMap ((G.map Y (point a)).app _ h) default ∈ W) →
    ∃ f, (G.map X Y).app L f = w

omit hG in
/-- The value of a composite with a simplicial functor. -/
theorem value_mapOfEnriched {m L : SimplexCategoryᵒᵖ} (σ : (SimplicialNerve D).obj m)
    {i j : Fin (m.unop.len + 1)} (p : SimplicialNerve.HornFilling.Chain.{u} i j L) :
    value ((CoherentNerve.mapOfEnriched G).app m σ) p =
      (G.map (σ.obj (pt i)) (σ.obj (pt j))).app L (value σ p) :=
  rfl

omit hG in
/-- A simplicial functor carries identified simplices to identified simplices. -/
theorem map_castHom_heq {X X' Y Y' : D} (eX : X = X') (eY : Y = Y') {L : SimplexCategoryᵒᵖ}
    (f : (sHom X Y).obj L) : (G.map X' Y').app L (castHom eX eY f) ≍ (G.map X Y).app L f := by
  subst eX eY
  rfl

omit hG in
/-- Simplices with the same objects and the same image are equal. -/
theorem eq_of_mapOfEnriched_eq (hmap : ∀ X Y L, Function.Injective ((G.map X Y).app L))
    {m : SimplexCategoryᵒᵖ} {σ σ' : (SimplicialNerve D).obj m}
    (ho : ∀ b : Fin (m.unop.len + 1), σ.obj (pt b) = σ'.obj (pt b))
    (h : (CoherentNerve.mapOfEnriched G).app m σ = (CoherentNerve.mapOfEnriched G).app m σ') :
    σ = σ' :=
  SSet.coneSlice.simplex_ext ho fun a b _ p =>
    CoherentNerve.enriched_map_heq_cancel G hmap (ho a) (ho b)
      (congr_arg_heq (fun z : (SimplicialNerve (Fam U hC)).obj m => value z p) h)

omit hG in
/-- A simplex with given objects over it and values in the image has a lift with these objects. -/
theorem exists_mapOfEnriched_eq_of_obj (hmap : ∀ X Y L, Function.Injective ((G.map X Y).app L))
    {m : SimplexCategoryᵒᵖ} (τ : (OperadicNerve U hC).obj m) (M : Fin (m.unop.len + 1) → D)
    (hM : ∀ b, G.obj (M b) = τ.obj (pt b))
    (hval : ∀ b c L (p : SimplicialNerve.HornFilling.Chain.{u} b c L),
      ∃ f, (G.map (M b) (M c)).app L f = castHom (hM b).symm (hM c).symm (value τ p)) :
    ∃ σ : (SimplicialNerve D).obj m,
      (∀ b, σ.obj (pt b) = M b) ∧ (CoherentNerve.mapOfEnriched G).app m σ = τ := by
  choose f hf using hval
  have key : ∀ {X X' Y Y' Z Z' : Fam U hC} (eX : X = X') (eY : Y = Y') (eZ : Z = Z')
      {L : SimplexCategoryᵒᵖ} (u : (sHom X Y).obj L) (v : (sHom Y Z).obj L),
      castHom eX eZ (CoherentNerve.sComp u v) =
        CoherentNerve.sComp (castHom eX eY u) (castHom eY eZ v) := by
    intro X X' Y Y' Z Z' eX eY eZ L u v
    subst eX eY eZ
    rfl
  refine ⟨(show CoherentNerve.Diagram fun b : ULift.{u} (Fin (m.unop.len + 1)) => M b.down from
    { app := fun b c L p => f b.down c.down L p
      app_map := fun b c L L' θ p => hmap _ _ _ <| by
        rw [hf, NatTrans.naturality_apply (G.map _ _) θ, hf, SSet.coneSlice.map_castHom]
        exact congrArg (castHom _ _) (NatTrans.naturality_apply (τ.map _ _) θ p)
      app_id := fun b L => hmap _ _ _ <| by
        rw [hf, CoherentNerve.enriched_map_sId]
        refine eq_of_heq ((castHom_heq _ _ _).trans ?_)
        exact (heq_of_eq (SSet.coneSlice.value_self τ _)).trans
          (SSet.coneSlice.sId_heq (hM b.down).symm)
      app_comp := fun b c e L p q => hmap _ _ _ <| by
        rw [hf, CoherentNerve.enriched_map_sComp, hf, hf, ← key]
        exact congrArg (castHom _ _) (SSet.coneSlice.value_concat τ p q) }).toFunctor,
    fun _ => rfl, ?_⟩
  exact SSet.coneSlice.simplex_ext (fun b => hM b) fun b c L p =>
    (heq_of_eq (hf b c L p)).trans (castHom_heq _ _ _)

/-- **The map of parts of slices is a trivial fibration.** -/
theorem trivialFibrations_sliceLift (hmap : ∀ X Y L, Function.Injective ((G.map X Y).app L))
    (hinto : LiftsInto G P a) (hbetween : LiftsBetween G a) :
    trivialFibrations (sliceLift G hG P a) := by
  refine trivialFibrations_of_vertices _ (fun w => ?_) fun m y v hv => ?_
  · obtain ⟨Z, f, hT, hZ, hf⟩ := exists_hom_of_mem_fibre w.1.1.2
      (Y := G.obj (point a)) (congrArg (fun z => point z.1) w.1.2)
    have hP : P (vertex Z) := by
      refine (congrArg P ?_).mp (w.2 0)
      exact (eq_ofNerve_point _).trans (congrArg vertex hZ)
    obtain ⟨X, g, hg⟩ := hinto Z f hf hP
    let e : (SimplicialNerve D) _⦋1⦌ :=
      (CoherentNerve.ofNerve D).app _ (ComposableArrows.mk₁ g)
    have hnerve : (nerveMap (CoherentNerve.underlying G)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
        ComposableArrows.mk₁ ((CoherentNerve.underlying G).map g) := by
      refine ComposableArrows.ext₁ rfl rfl ?_
      exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
    have he : (CoherentNerve.mapOfEnriched G).app _ e = w.1.1.1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (HomologyTheories.ofNerve_comp_mapOfEnriched G) (op ⦋1⦌)) (ComposableArrows.mk₁ g)).trans
        ((congrArg ((CoherentNerve.ofNerve (Fam U hC)).app _)
          (hnerve.trans hg)).trans hT.symm)
    have hlast : (SimplicialNerve D).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _)).op e = a :=
      SSet.coneSlice.vertex_ext rfl
    refine ⟨⟨⟨e, hlast⟩, fun i => ?_⟩, Subtype.ext (Subtype.ext (Subtype.ext he))⟩
    refine (congrArg P ?_).mp (w.2 i)
    rw [NatTrans.naturality_apply]
    refine congrArg ((OperadicNerve U hC).map _) ?_
    show _ = (CoherentNerve.mapOfEnriched G).app _
      ((SimplicialNerve D).map (SSet.overVertex.initialFace ⦋0⦌).op e)
    rw [NatTrans.naturality_apply, he]
    rfl
  -- the simplex below and the objects over its vertices
  let τ : (OperadicNerve U hC) _⦋m + 1⦌ := y.1.1.1
  let src : Fin (m + 1) → D := fun i => (v i).1.1.obj (pt (0 : Fin 2))
  let A : D := point a
  let M : Fin (m + 2) → D := Fin.lastCases A src
  have hend : ∀ i, (v i).1.1.obj (pt (1 : Fin 2)) = A := fun i => congrArg point (v i).1.2
  have hv' : ∀ i, (CoherentNerve.mapOfEnriched G).app _ (v i).1.1 =
      (OperadicNerve U hC).map (extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).op τ :=
    fun i => congrArg (fun z => z.1.1.1) (hv i)
  have hext : ∀ (i : Fin (m + 1)), (extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).toOrderHom
      (0 : Fin 2) = i.castSucc := fun i =>
    extendLast_castSucc (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) 0
  have hext' : ∀ (i : Fin (m + 1)), (extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).toOrderHom
      (1 : Fin 2) = Fin.last _ := fun i =>
    extendLast_last (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)
  have hM : ∀ b, G.obj (M b) = τ.obj (pt b) := by
    intro b
    induction b using Fin.lastCases with
    | last =>
      simp only [M, Fin.lastCases_last]
      exact (congrArg (fun z => point z.1) y.1.2).symm
    | cast i =>
      simp only [M, Fin.lastCases_castSucc]
      exact (congrArg (fun z : (OperadicNerve U hC) _⦋1⦌ => z.obj (pt (0 : Fin 2))) (hv' i)).trans
        (congrArg (fun b => τ.obj (pt b)) (hext i))
  -- the morphisms to the last object and their images
  have hg : ∀ b, ∃ g : (sHom (M b) A).obj (op ⦋0⦌),
      ∀ (q : SimplicialNerve.HornFilling.Chain.{u} b (Fin.last (m + 1)) (op ⦋0⦌)),
        (∀ l, (q.obj l).I = ({⟨b⟩, ⟨Fin.last (m + 1)⟩} : Set (ULift.{u} (Fin (m + 2))))) →
          (G.map (M b) A).app _ g ≍ value τ q := by
    intro b
    induction b using Fin.lastCases with
    | last =>
      refine ⟨castHom (Fin.lastCases_last (motive := fun _ => D)).symm rfl
        (CoherentNerve.sId A _), fun q _ => (map_castHom_heq _ _ _).trans ?_⟩
      refine (heq_of_eq (CoherentNerve.enriched_map_sId G A _)).trans ?_
      refine HEq.trans ?_ (heq_of_eq (SSet.coneSlice.value_self τ q).symm)
      exact SSet.coneSlice.sId_heq (congrArg (fun z => point z.1) y.1.2).symm
    | cast i =>
      let c : SimplicialNerve.HornFilling.Chain.{u} (0 : Fin 2) (1 : Fin 2) (op ⦋0⦌) :=
        CoherentNerve.Chains.edge (ULift.up 0) (ULift.up 1) (Fin.zero_le _) _
      refine ⟨castHom (Fin.lastCases_castSucc (motive := fun _ => D) i).symm (hend i)
        (value (v i).1.1 c), fun q hq => (map_castHom_heq _ _ _).trans ?_⟩
      refine (heq_of_eq (value_mapOfEnriched (G := G) (v i).1.1 c).symm).trans ?_
      refine (congr_arg_heq (fun z : (OperadicNerve U hC) _⦋1⦌ => value z c) (hv' i)).trans ?_
      refine SimplicialNerve.HornFilling.app_heq_of_chain τ (hext i) (hext' i) fun l => ?_
      rw [hq l]
      show _ '' ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 2))) = _
      rw [Set.image_pair]
      exact congrArg₂ (fun s t => ({s, t} : Set (ULift.{u} (Fin (m + 2)))))
        (congrArg ULift.up (hext i)) (congrArg ULift.up (hext' i))
  choose g hg using hg
  -- values between the objects lift
  have hval : ∀ b c L (p : SimplicialNerve.HornFilling.Chain.{u} b c L),
      ∃ f, (G.map (M b) (M c)).app L f = castHom (hM b).symm (hM c).symm (value τ p) := by
    intro b c L p
    have hbc : b ≤ c := SimplicialNerve.HornFilling.le_of_chain p
    have hA : τ.obj (pt (Fin.last (m + 1))) = G.obj A := congrArg (fun z => point z.1) y.1.2
    refine hbetween _ _ (g b) (g c) L _ ?_ fun t W hW hgW => ?_
    · have key : ∀ {X X' Y Y' : Fam U hC} (eX : X = X') (eY : Y = Y') (w : (sHom X Y).obj L),
          (∃ e : X.1 = Y.1, ∀ t i, Fam.Hom.index (Fam.simplexMap w t) i = some (Fin.cast e i)) →
            ∃ e : X'.1 = Y'.1, ∀ t i,
              Fam.Hom.index (Fam.simplexMap (castHom eX eY w) t) i = some (Fin.cast e i) := by
        intro X X' Y Y' eX eY w h
        subst eX eY
        exact h
      exact key _ _ _ ⟨_, fun t i => (isOver_of_mem_ofSimplex y.1.1.2).index ⟨b⟩ ⟨c⟩ L p t i⟩
    · let q₀ : SimplicialNerve.HornFilling.Chain.{u} c (Fin.last (m + 1)) L :=
        CoherentNerve.Chains.edge (ULift.up c) (ULift.up _) (Fin.le_last c) L
      let W' : Set (τ.obj (pt b) ⟶ τ.obj (pt (Fin.last (m + 1)))) :=
        (hM b).symm ▸ hA.symm ▸ W
      have key : ∀ {X X' Y Y' : Fam U hC} (eX : X = X') (eY : Y = Y') (S : Set (X' ⟶ Y')),
          IsClopen S → IsClopen (eX.symm ▸ eY.symm ▸ S : Set (X ⟶ Y)) ∧
            ∀ (L : SimplexCategoryᵒᵖ) (u : (sHom X Y).obj L)
              (t : stdSimplex ℝ (Fin (L.unop.len + 1))),
              (Fam.simplexMap u t ∈ (eX.symm ▸ eY.symm ▸ S : Set (X ⟶ Y))) ↔
                Fam.simplexMap (castHom eX eY u) t ∈ S := by
        intro X X' Y Y' eX eY S hS
        subst eX eY
        exact ⟨hS, fun _ _ _ => Iff.rfl⟩
      obtain ⟨hW', hmem⟩ := key (hM b).symm hA W hW
      let e₀ : ∀ d : Fin (m + 2),
          SimplicialNerve.HornFilling.Chain.{u} d (Fin.last (m + 1)) (op ⦋0⦌) := fun d =>
        CoherentNerve.Chains.edge (ULift.up d) (ULift.up _) (Fin.le_last d) (op ⦋0⦌)
      have hg₀ : ∀ d (q : SimplicialNerve.HornFilling.Chain.{u} d (Fin.last (m + 1)) (op ⦋0⦌)),
          (∀ l, (q.obj l).I = ({⟨d⟩, ⟨Fin.last (m + 1)⟩} : Set (ULift.{u} (Fin (m + 2))))) →
          castHom (hM d).symm hA (value τ q) = (G.map (M d) A).app _ (g d) := fun d q hq =>
        eq_of_heq ((castHom_heq _ _ _).trans (hg d q hq).symm)
      have hin : ∀ q : SimplicialNerve.HornFilling.Chain.{u} b (Fin.last (m + 1)) L,
          Fam.simplexMap (castHom (hM b).symm hA (value τ q)) t ∈ W := fun q =>
        (hmem L _ t).1 (simplexMap_value_mem τ hW'
          (fun q' hq' => (hmem _ _ _).2 ((hg₀ b q' hq').symm ▸ hgW)) q t)
      have hc : Fam.simplexMap (castHom (hM c).symm hA (value τ q₀)) t =
          Fam.simplexMap ((G.map (M c) A).app _ (g c)) default := by
        let θ : op ⦋0⦌ ⟶ L := (SimplexCategory.const L.unop ⦋0⦌ 0).op
        have e : value τ q₀ = (sHom _ _).map θ (value τ (e₀ c)) :=
          (congrArg (value τ) (SimplicialNerve.HornFilling.chain_ext fun _ => rfl)).trans
            (NatTrans.naturality_apply (τ.map (pt c) (pt (Fin.last (m + 1)))) θ (e₀ c))
        rw [e, ← SSet.coneSlice.map_castHom, hg₀ c _ fun _ => rfl]
        exact congrArg (Fam.simplexMap ((G.map (M c) A).app _ (g c))) (Subsingleton.elim _ _)
      rw [← hc, simplexMap_castHom_comp]
      refine (congrArg (fun w => Fam.simplexMap (castHom (hM b).symm hA w) t ∈ W)
        (SSet.coneSlice.value_concat τ p q₀)).mp (hin _)
  obtain ⟨σ, hσobj, hσ⟩ := exists_mapOfEnriched_eq_of_obj hmap (m := op ⦋m + 1⦌) τ M hM hval
  have hlast : (SimplicialNerve D).map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op σ = a := by
    refine SSet.coneSlice.vertex_ext ((hσobj (Fin.last (m + 1))).trans ?_)
    exact Fin.lastCases_last
  have hmem : (⟨σ, hlast⟩ : (SSet.overVertex a).obj (op ⦋m⦌)) ∈ (partOver G P a).obj _ := by
    intro i
    refine (congrArg P ?_).mp (y.2 i)
    rw [NatTrans.naturality_apply]
    refine congrArg ((OperadicNerve U hC).map _) ?_
    show _ = (CoherentNerve.mapOfEnriched G).app _
      ((SimplicialNerve D).map (SSet.overVertex.initialFace ⦋m⦌).op σ)
    rw [NatTrans.naturality_apply, hσ]
    rfl
  refine ⟨⟨⟨σ, hlast⟩, hmem⟩, ⟨Subtype.ext (Subtype.ext (Subtype.ext hσ)), fun i => ?_⟩,
    fun x' hx' => ?_⟩
  · refine Subtype.ext (Subtype.ext (eq_of_mapOfEnriched_eq hmap (fun b => ?_) ?_))
    · refine Eq.trans (hσobj ((extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).toOrderHom b)) ?_
      induction b using Fin.lastCases with
      | last =>
        rw [extendLast_last]
        exact (Fin.lastCases_last (motive := fun _ => D)).trans (hend i).symm
      | cast j =>
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rw [extendLast_castSucc]
        exact Fin.lastCases_castSucc (motive := fun _ => D) i
    · refine (NatTrans.naturality_apply (CoherentNerve.mapOfEnriched G) _ σ).trans ?_
      rw [hσ]
      exact (hv' i).symm
  · refine Subtype.ext (Subtype.ext (eq_of_mapOfEnriched_eq hmap (fun b => ?_) ?_))
    · refine Eq.trans ?_ (hσobj b).symm
      induction b using Fin.lastCases with
      | last =>
        exact (congrArg point x'.1.2).trans (Fin.lastCases_last (motive := fun _ => D)).symm
      | cast j =>
        refine Eq.trans ?_ (Fin.lastCases_castSucc (motive := fun _ => D) j).symm
        refine Eq.trans (congrArg (fun b => x'.1.1.obj (pt b)) (hext j).symm) ?_
        exact congrArg (fun z => z.1.1.obj (pt (0 : Fin 2))) (hx'.2 j)
    · exact (congrArg (fun z => z.1.1.1) hx'.1).trans hσ.symm

end FieldTheoryResults.DefectTriple

end
