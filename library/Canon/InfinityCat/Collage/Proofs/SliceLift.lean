import Canon.InfinityCat.Collage.Proofs.ConeSpace
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# The cone space as a part of a slice

Let `F : E ⥤ C` be a functor to a simplicial category, `x` an object of `C` and `α a : M a ⟶
Map(F a, x)` a natural family of monomorphisms, each a full part of the mapping object.  A cone
gives a chain of `E` together with a simplex of the slice of the coherent nerve over `x`, and this
identifies the cone space with the full part of the base change of that slice to the nerve of `E`
on the vertices `(e, φ : F e ⟶ x)` with `φ` in the image of `α e`.

## Main definitions and results

* `CoherentNerve.Collage.coneToBaseChange`: the map out of the cone space.
* `CoherentNerve.Collage.mono_coneToBaseChange`: it is a monomorphism.
* `CoherentNerve.Collage.range_coneToBaseChange`: its image is full on `coneVertices`.
* `CoherentNerve.Collage.exists_sliceVertex`, `CoherentNerve.Collage.mem_coneVertices_iff`: the
  vertices.
-/

universe v u

open CategoryTheory Opposite SimplicialCategory MonoidalCategory SSet

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composites of equal simplices given with their ends are equal. -/
theorem sigma_sComp {X Y Z X' Y' Z' : C} {d : SimplexCategoryᵒᵖ} {p : (sHom X Y).obj d}
    {q : (sHom Y Z).obj d} {p' : (sHom X' Y').obj d} {q' : (sHom Y' Z').obj d}
    (hp : (⟨X, Y, p⟩ : Σ P Q : C, (sHom P Q).obj d) = ⟨X', Y', p'⟩)
    (hq : (⟨Y, Z, q⟩ : Σ P Q : C, (sHom P Q).obj d) = ⟨Y', Z', q'⟩) :
    (⟨X, Z, sComp p q⟩ : Σ P Q : C, (sHom P Q).obj d) = ⟨X', Z', sComp p' q'⟩ := by
  obtain rfl : X = X' := congrArg Sigma.fst hp
  obtain rfl : Y = Y' := congrArg (fun t => t.2.1) hp
  obtain rfl : Z = Z' := congrArg (fun t => t.2.1) hq
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hp hq
  rw [hp, hq]

/-- Faces of equal simplices given with their ends are equal. -/
theorem sigma_sHom_map {X Y X' Y' : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {p : (sHom X Y).obj d} {p' : (sHom X' Y').obj d}
    (hp : (⟨X, Y, p⟩ : Σ P Q : C, (sHom P Q).obj d) = ⟨X', Y', p'⟩) :
    (⟨X, Y, (sHom X Y).map θ p⟩ : Σ P Q : C, (sHom P Q).obj d') =
      ⟨X', Y', (sHom X' Y').map θ p'⟩ :=
  congrArg (fun t : Σ P Q : C, (sHom P Q).obj d =>
    (⟨t.1, t.2.1, (sHom t.1 t.2.1).map θ t.2.2⟩ : Σ P Q : C, (sHom P Q).obj d')) hp

open Simplicial in
/-- A path out of a point other than its end is the path to the last point before the end
followed by the step to the end. -/
theorem Chains.exists_eq_comp_edge {J : Type v} [LinearOrder J] [Finite J] {a b : J} (hab : a ≠ b)
    (P : (Chains a b) _⦋0⦌) :
    ∃ (c : J) (hcb : c ≤ b) (_ : c ≠ b) (L : (Chains a c) _⦋0⦌),
      P = Chains.comp L (Chains.edge c b hcb _) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  let S : Finset J := Finset.univ.filter fun t => t ∈ (P.obj 0).I ∧ t ≠ b
  have haS : a ∈ S := by simp [S, hab, (P.obj 0).left]
  let c : J := S.max' ⟨a, haS⟩
  obtain ⟨hc, hcb⟩ : c ∈ (P.obj 0).I ∧ c ≠ b := (Finset.mem_filter.1 (S.max'_mem ⟨a, haS⟩)).2
  have hle : c ≤ b := (P.obj 0).le_right c hc
  refine ⟨c, hle, hcb, Chains.cutLeft c ((P.obj 0).left_le c hc) P, ?_⟩
  refine Chains.ext fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [Chains.comp_obj, Chains.cutLeft_obj, Chains.edge_obj]
  ext t
  refine ⟨fun ht => ?_, ?_⟩
  · by_cases htb : t = b
    · exact Or.inr (Or.inr htb)
    · exact Or.inl (Or.inl ⟨ht, S.le_max' t (by simp [S, ht, htb])⟩)
  · rintro ((⟨ht, -⟩ | rfl) | (rfl | rfl))
    · exact ht
    · exact hc
    · exact hc
    · exact (P.obj 0).right

namespace Collage

variable {E : Type u} [Category.{v} E] {M : Eᵒᵖ ⥤ SSet.{v}}

/-- The object of the category that an object other than the tip is. -/
def baseObj : ∀ X : Collage M, IsBase X → E
  | base a, _ => a
  | tip, h => h.elim

/-- The morphism of the category that a map between two objects other than the tip is. -/
def baseHom : ∀ {X Y : Collage M} (hX : IsBase X) (hY : IsBase Y) {d : SimplexCategoryᵒᵖ},
    (homObj M X Y).obj d → (baseObj X hX ⟶ baseObj Y hY)
  | base _, base _, _, _, _, f => f
  | tip, _, hX, _, _, _ => hX.elim
  | base _, tip, _, hY, _, _ => hY.elim

/-- A map between two objects other than the tip, given with its ends, is its morphism. -/
theorem sigma_baseHom : ∀ {X Y : Collage M} (hX : IsBase X) (hY : IsBase Y)
    {d : SimplexCategoryᵒᵖ} (p : (homObj M X Y).obj d),
    (⟨X, Y, p⟩ : Σ P Q : Collage M, (sHom P Q).obj d) =
      ⟨base (baseObj X hX), base (baseObj Y hY), baseHom hX hY p⟩
  | base _, base _, _, _, _, _ => rfl
  | tip, _, hX, _, _, _ => hX.elim
  | base _, tip, _, hY, _, _ => hY.elim

/-- The simplicial operators fix the morphisms. -/
theorem baseHom_map : ∀ {X Y : Collage M} (hX : IsBase X) (hY : IsBase Y)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (p : (homObj M X Y).obj d),
    baseHom hX hY ((homObj M X Y).map θ p) = baseHom hX hY p
  | base _, base _, _, _, _, _, _, _ => rfl
  | tip, _, hX, _, _, _, _, _ => hX.elim
  | base _, tip, _, hY, _, _, _, _ => hY.elim

/-- Composition restricts to composition of the morphisms. -/
theorem baseHom_sComp : ∀ {X Y Z : Collage M} (hX : IsBase X) (hY : IsBase Y) (hZ : IsBase Z)
    {d : SimplexCategoryᵒᵖ} (p : (sHom X Y).obj d) (q : (sHom Y Z).obj d),
    baseHom hX hZ (sComp p q) = baseHom hX hY p ≫ baseHom hY hZ q
  | base _, base _, base _, _, _, _, _, _, _ => rfl
  | tip, _, _, hX, _, _, _, _, _ => hX.elim
  | base _, tip, _, _, hY, _, _, _, _ => hY.elim
  | base _, base _, tip, _, _, hZ, _, _, _ => hZ.elim

/-- The identity simplices are identities of the category. -/
theorem baseHom_sId : ∀ {X : Collage M} (hX : IsBase X) (d : SimplexCategoryᵒᵖ),
    baseHom hX hX (sId X d) = 𝟙 _
  | base _, _, _ => rfl
  | tip, hX, _ => hX.elim

open Simplicial

variable {n : ℕ}

/-- On the vertices other than the last the simplicial functor `S` is the chain `e`. -/
def IsChainOf
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M))
    (e : ComposableArrows E n) : Prop :=
  ∀ (i j : Fin (n + 1)) (h : i ≤ j) (d : SimplexCategoryᵒᵖ)
    (s : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)).obj d),
      chainValue S d ⟨_, _, s⟩ = ⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩

section chain

variable (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M))
  (hS : ∀ i : Fin (n + 1), IsBase (S.obj ⟨ULift.up i.castSucc⟩))

/-- The morphism on a chain of paths depends only on the ends of the chain. -/
theorem baseHom_chainValue_congr {i j : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)).obj d) (h : i ≤ j) :
    baseHom (hS i) (hS j) ((S.map _ _).app d s) =
      baseHom (hS i) (hS j) ((S.map _ _).app (op ⦋0⦌)
        (Chains.edge (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)
          (Fin.castSucc_le_castSucc_iff.2 h) _)) := by
  let P := (Chains _ _).map (d.unop.const ⦋0⦌ 0).op
    ((Chains _ _).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s)
  have h₀ : baseHom (hS i) (hS j) ((S.map _ _).app d s) =
      baseHom (hS i) (hS j) ((S.map _ _).app (op ⦋0⦌)
        ((Chains _ _).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s)) := by
    rw [NatTrans.naturality_apply]
    exact (baseHom_map _ _ _ _).symm
  rw [h₀]
  generalize (Chains _ _).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s = Q
  let η : (Chains.edge (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)
      (Fin.castSucc_le_castSucc_iff.2 h) (op ⦋0⦌)).obj 0 ⟶ Q.obj 0 :=
    ⟨⟨⟨by
      rintro t (rfl | rfl)
      exacts [(Q.obj 0).left, (Q.obj 0).right]⟩⟩⟩
  let ε : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)) _⦋1⦌ :=
    ComposableArrows.mk₁ η
  have h₁ : (Chains _ _).map (SimplexCategory.δ (1 : Fin 2)).op ε =
      Chains.edge (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)
        (Fin.castSucc_le_castSucc_iff.2 h) (op ⦋0⦌) :=
    Chains.ext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  have h₂ : (Chains _ _).map (SimplexCategory.δ (0 : Fin 2)).op ε = Q :=
    Chains.ext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  rw [← h₁, ← h₂, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact (baseHom_map _ _ _ _).trans (baseHom_map _ _ _ _).symm

/-- The chain of the category underlying a simplicial functor with all but the last vertex
other than the tip. -/
def chainArrows : ComposableArrows E n where
  obj i := baseObj _ (hS i)
  map {i j} f := baseHom (hS i) (hS j) ((S.map _ _).app (op ⦋0⦌)
    (Chains.edge (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)
      (Fin.castSucc_le_castSucc_iff.2 (leOfHom f)) _))
  map_id i := by
    rw [← baseHom_chainValue_congr S hS (Chains.id _ (op ⦋0⦌)) le_rfl, ← baseHom_sId (hS i) _]
    exact congrArg (baseHom (hS i) (hS i)) (map_app_id S (ULift.up i.castSucc) (op ⦋0⦌))
  map_comp {i j k} f g := by
    rw [← baseHom_sComp, ← baseHom_chainValue_congr S hS (Chains.comp
      (Chains.edge (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)
        (Fin.castSucc_le_castSucc_iff.2 (leOfHom f)) (op ⦋0⦌))
      (Chains.edge (ULift.up.{v} j.castSucc) (ULift.up.{v} k.castSucc)
        (Fin.castSucc_le_castSucc_iff.2 (leOfHom g)) (op ⦋0⦌))) (leOfHom (f ≫ g))]
    exact congrArg (baseHom (hS i) (hS k)) (map_app_comp S _ _)

/-- It is the chain of the simplicial functor. -/
theorem isChainOf_chainArrows : IsChainOf S (chainArrows S hS) := fun i j h d s => by
  refine (sigma_baseHom (hS i) (hS j) _).trans ?_
  rw [baseHom_chainValue_congr S hS s h]
  rfl

end chain

variable {S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M)}

/-- A simplicial functor has one chain. -/
theorem IsChainOf.eq {e e' : ComposableArrows E n} (he : IsChainOf S e) (he' : IsChainOf S e') :
    e = e' := by
  have key : ∀ i j (h : i ≤ j), (⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩ :
      Σ P Q : Collage M, (sHom P Q) _⦋0⦌) =
        ⟨base (e'.obj i), base (e'.obj j), e'.map (homOfLE h)⟩ := fun i j h =>
    (he i j h _ (Chains.edge (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)
      (Fin.castSucc_le_castSucc_iff.2 h) (op ⦋0⦌))).symm.trans
      (he' i j h _ (Chains.edge (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)
        (Fin.castSucc_le_castSucc_iff.2 h) (op ⦋0⦌)))
  refine Functor.hext (fun i => ?_) fun i j f => ?_
  · exact Collage.base.inj (congrArg Sigma.fst (key i i le_rfl))
  · rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _]
    have h := key i j (leOfHom f)
    have hi : e.obj i = e'.obj i := Collage.base.inj (congrArg Sigma.fst h)
    have hj : e.obj j = e'.obj j := Collage.base.inj (congrArg (fun t => t.2.1) h)
    revert h
    generalize e.map (homOfLE (leOfHom f)) = p
    generalize e'.map (homOfLE (leOfHom f)) = q
    revert p q
    generalize e.obj i = a at hi ⊢
    generalize e.obj j = b at hj ⊢
    subst hi hj
    intro p q h
    exact heq_of_eq (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2)

/-- The chain of a simplex after a simplicial operator of the slice. -/
theorem IsChainOf.whiskerLeft {m m' : SimplexCategory} (g : m' ⟶ m)
    {S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m.len + 2)))) (Collage M)}
    {e : ComposableArrows E m.len} (he : IsChainOf S e) :
    IsChainOf (n := m'.len)
      ((SimplicialNerve (Collage M)).map (overVertex.extendLast g).op S)
      (e.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) := fun i j h d s => by
  refine (chainValue_map S (overVertex.extendLast g) d s).trans ?_
  have hi : ∀ i, (overVertex.extendLast g).toOrderHom.uliftMap (ULift.up.{v} i.castSucc) =
      ULift.up.{v} (g.toOrderHom i).castSucc := fun i =>
    ULift.ext _ _ (overVertex.extendLast_castSucc g i)
  obtain ⟨s', hs'⟩ : ∃ s' : (Chains (ULift.up.{v} (g.toOrderHom i).castSucc)
      (ULift.up.{v} (g.toOrderHom j).castSucc)).obj d,
      (⟨_, _, Chains.push (overVertex.extendLast g).toOrderHom.uliftMap s⟩ :
        Σ a b : ULift.{v} (Fin (m.len + 2)), (Chains a b).obj d) = ⟨_, _, s'⟩ := by
    generalize Chains.push (overVertex.extendLast g).toOrderHom.uliftMap s = t
    revert t
    rw [hi i, hi j]
    exact fun t => ⟨t, rfl⟩
  exact (congrArg (chainValue S d) hs').trans (he _ _ (g.toOrderHom.monotone h) d s')

variable (F : E ⥤ C) (x : C) (α : ∀ a : E, M.obj (op a) ⟶ sHom (F.obj a) x)
  (hα : ∀ {a b : E} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ) (m : (M.obj (op b)).obj d),
    (α a).app d ((M.map f.op).app d m) =
      (sHomComp _ _ _).app d (constSimplex (F.map f) d, (α b).app d m))

/-- The value in `C` of a simplex of the collage given with its ends. -/
def descSigma {d : SimplexCategoryᵒᵖ} (t : Σ P Q : Collage M, (sHom P Q).obj d) :
    Σ P Q : C, (sHom P Q).obj d :=
  ⟨descObj F x t.1, descObj F x t.2.1, descApp F x α d t.2.2⟩

/-- The values of a simplicial functor followed by the one out of the collage. -/
theorem chainValue_comp_desc
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) (Collage M))
    (d : SimplexCategoryᵒᵖ) (t : Σ a b, (Chains a b).obj d) :
    chainValue (S.comp SSet (desc F x α hα)) d t = descSigma F x α (chainValue S d t) :=
  rfl

/-- The base change of the slice over `x` along the nerve of `F`. -/
def sliceBaseChange : (nerve E ⊗ SSet.overVertex (vertexOf x)).Subcomplex :=
  SSet.baseChange.complex (SSet.overVertex.forget (vertexOf x)) (nerveMap F ≫ ofNerve C)

/-- A cone gives a simplex of the slice over `x`. -/
def coneToSlice : (coneSpace M : SSet.{max u v}) ⟶ SSet.overVertex (vertexOf x) where
  app d := ↾fun σ => ⟨(mapOfEnriched (desc F x α hα)).app _ σ.1.1, by
    rw [← NatTrans.naturality_apply, σ.1.2]
    exact eq_ofNerve_zero ((mapOfEnriched (desc F x α hα)).app _ (tipVertex M))⟩
  naturality d d' g := by
    refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
    exact NatTrans.naturality_apply (mapOfEnriched (desc F x α hα))
      (SSet.overVertex.extendLast g.unop).op σ.1.1

/-- A cone gives its chain of the category. -/
def coneToNerve : (coneSpace M : SSet.{max u v}) ⟶ nerve E where
  app d := ↾fun σ => chainArrows (n := d.unop.len) σ.1.1 σ.2
  naturality d d' g := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    exact (isChainOf_chainArrows _ _).eq
      ((isChainOf_chainArrows (n := d.unop.len) σ.1.1 σ.2).whiskerLeft g.unop)

/-- The chain of a cone followed by `F` is the base of its simplex of the slice. -/
theorem mem_sliceBaseChange {d : SimplexCategoryᵒᵖ} (σ : (coneSpace M : SSet.{max u v}).obj d) :
    ((coneToNerve.app d σ, (coneToSlice F x α hα).app d σ) :
      (nerve E ⊗ SSet.overVertex (vertexOf x)).obj d) ∈ (sliceBaseChange F x).obj d := by
  refine enrichedFunctor_ext_of_sigma fun i j k s => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  have h : i ≤ j :=
    Chains.le_of_chain (a := ULift.up.{v} i) (b := ULift.up.{v} j) (d := k) s
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 2))))
    (Collage M) := σ.1.1
  refine Eq.trans ?_ (chainValue_map (S.comp SSet (desc F x α hα))
    (SSet.overVertex.initialFace d.unop) k s).symm
  refine Eq.trans ?_ (congrArg (descSigma F x α)
    (isChainOf_chainArrows S σ.2 i j h k
      (Chains.push (SSet.overVertex.initialFace d.unop).toOrderHom.uliftMap s))).symm
  exact congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj k))
    (constMap_app _ ⟨ULift.up.{v} i⟩ ⟨ULift.up.{v} j⟩ (ULift.up_le.2 h) k s)

/-- The map from the cone space to the base change of the slice. -/
def coneToBaseChange : (coneSpace M : SSet.{max u v}) ⟶ (sliceBaseChange F x : SSet.{max u v}) :=
  SSet.Subcomplex.lift (CartesianMonoidalCategory.lift coneToNerve (coneToSlice F x α hα)) (by
    rintro d _ ⟨σ, rfl⟩
    exact mem_sliceBaseChange F x α hα σ)

/-- The vertices `(e, φ : F e ⟶ x)` of the base change with `φ` in the image of `α e`. -/
def coneVertices : Set ((sliceBaseChange F x : SSet.{max u v}) _⦋0⦌) :=
  {p | ∃ m : (M.obj (op (p.1.1.obj 0))) _⦋0⦌,
    chainValue (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (0 + 2)))) C
      from p.1.2.1) (op ⦋0⦌) ⟨_, _, Chains.edge (ULift.up 0) (ULift.up 1) (by simp) _⟩ =
        ⟨F.obj (p.1.1.obj 0), x, (α (p.1.1.obj 0)).app _ m⟩}

/-- A map of the collage to the tip is determined by its image under the functor out of the
collage. -/
theorem descApp_injective (hmono : ∀ a, Mono (α a)) {d : SimplexCategoryᵒᵖ} :
    ∀ {X Y : Collage M}, ¬ IsBase Y → Function.Injective (descApp F x α d (X := X) (Y := Y)) := by
  rintro X (b | _) hY
  · exact absurd trivial hY
  rcases X with a | _
  · have := hmono a
    exact (mono_iff_injective ((α a).app d)).1 inferInstance
  · exact fun p q _ => PUnit.ext p q

/-- Two simplices of the collage given with their ends are equal when their ends are, the target
is the tip and the images are equal. -/
theorem eq_of_descSigma_eq (hmono : ∀ a, Mono (α a)) {d : SimplexCategoryᵒᵖ}
    {v v' : Σ P Q : Collage M, (sHom P Q).obj d} (h₁ : v.1 = v'.1) (h₂ : v.2.1 = v'.2.1)
    (hY : ¬ IsBase v.2.1) (h : descSigma F x α v = descSigma F x α v') : v = v' := by
  obtain ⟨P, Q, p⟩ := v
  obtain ⟨P', Q', p'⟩ := v'
  cases h₁
  cases h₂
  have h' := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
  obtain rfl : p = p' := descApp_injective F x α hmono hY h'
  rfl

section lift

variable (T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) C)
  (e : ComposableArrows E n)

/-- The objects of a lift: those of the chain and then the tip. -/
def liftObj (a : ULift.{v} (Fin (n + 2))) : Collage M :=
  Fin.lastCases tip (fun i => base (e.obj i)) a.down

/-- The objects of a lift other than the last. -/
theorem liftObj_castSucc (i : Fin (n + 1)) :
    liftObj (M := M) e (ULift.up.{v} i.castSucc) = base (e.obj i) :=
  Fin.lastCases_castSucc (motive := fun _ => Collage M) i

/-- The last object of a lift is the tip. -/
theorem liftObj_last : liftObj (M := M) e (ULift.up.{v} (Fin.last (n + 1))) = tip :=
  Fin.lastCases_last (motive := fun _ => Collage M)

/-- The condition on the value of a lift of `T` with chain `e` on a chain of paths. -/
def IsLiftValue {a b : ULift.{v} (Fin (n + 2))} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (p : (sHom (liftObj (M := M) e a) (liftObj e b)).obj d) : Prop :=
  descSigma F x α ⟨liftObj e a, liftObj e b, p⟩ = chainValue T d ⟨a, b, s⟩ ∧
    ∀ (i j : Fin (n + 1)) (h : i ≤ j), a = ULift.up i.castSucc → b = ULift.up j.castSucc →
      (⟨liftObj e a, liftObj e b, p⟩ : Σ P Q : Collage M, (sHom P Q).obj d) =
        ⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩

variable {T e}

include hα in
/-- The value on any path to the last vertex is in the image when those on the edges to it
are. -/
theorem exists_eq_app_path
    (hbase : ∀ (i j : Fin (n + 1)) (h : i ≤ j) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)).obj d),
      chainValue T d ⟨_, _, s⟩ =
        descSigma F x α ⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩)
    (hedge : ∀ c : Fin (n + 1), ∃ m : (M.obj (op (e.obj c))) _⦋0⦌,
      chainValue T (op ⦋0⦌) ⟨_, _, Chains.edge (ULift.up.{v} c.castSucc)
        (ULift.up.{v} (Fin.last (n + 1))) (Fin.le_last _) _⟩ =
          ⟨F.obj (e.obj c), x, (α (e.obj c)).app _ m⟩)
    {i : Fin (n + 1)}
    (P : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} (Fin.last (n + 1)))) _⦋0⦌) :
    ∃ m : (M.obj (op (e.obj i))) _⦋0⦌,
      chainValue T (op ⦋0⦌) ⟨_, _, P⟩ = ⟨F.obj (e.obj i), x, (α (e.obj i)).app _ m⟩ := by
  obtain ⟨⟨c⟩, hle, hc, L, rfl⟩ := Chains.exists_eq_comp_edge
    (fun h => (Fin.castSucc_lt_last i).ne (congrArg ULift.down h)) P
  obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 fun h => hc (ULift.ext _ _ h)
  have hic : i ≤ c := Fin.castSucc_le_castSucc_iff.1 (Chains.le_of_chain
    (a := ULift.up.{v} i.castSucc) (b := ULift.up.{v} c.castSucc) L)
  obtain ⟨m, hm⟩ := hedge c
  refine ⟨(M.map (e.map (homOfLE hic)).op).app _ m, ?_⟩
  refine Eq.trans ?_ ((sigma_sComp (hbase i c hic _ L) hm).trans
    (congrArg (fun p => (⟨F.obj (e.obj i), x, p⟩ : Σ P Q : C, (sHom P Q) _⦋0⦌))
      (hα (e.map (homOfLE hic)) _ m).symm))
  exact congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q) _⦋0⦌)) (map_app_comp T L _)

include hα in
/-- A simplicial functor over `F` on all but the last vertex, with value `x` there and edges to it
in the image, lifts uniquely to the collage on each chain of paths. -/
theorem existsUnique_isLiftValue (hmono : ∀ a, Mono (α a))
    (hfull : ∀ (a : E) (d : SimplexCategoryᵒᵖ) (p : (sHom (F.obj a) x).obj d),
      (∀ i : Fin (d.unop.len + 1), (sHom (F.obj a) x).map
        (SimplexCategory.const ⦋0⦌ d.unop i).op p ∈ Set.range ((α a).app _)) →
          p ∈ Set.range ((α a).app d))
    (hbase : ∀ (i j : Fin (n + 1)) (h : i ≤ j) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)).obj d),
      chainValue T d ⟨_, _, s⟩ =
        descSigma F x α ⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩)
    (htip : T.obj ⟨ULift.up (Fin.last (n + 1))⟩ = x)
    (hedge : ∀ c : Fin (n + 1), ∃ m : (M.obj (op (e.obj c))) _⦋0⦌,
      chainValue T (op ⦋0⦌) ⟨_, _, Chains.edge (ULift.up.{v} c.castSucc)
        (ULift.up.{v} (Fin.last (n + 1))) (Fin.le_last _) _⟩ =
          ⟨F.obj (e.obj c), x, (α (e.obj c)).app _ m⟩)
    {a b : ULift.{v} (Fin (n + 2))} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    ∃! p, IsLiftValue F x α T e s (a := a) (b := b) p := by
  have hab : a ≤ b := Chains.le_of_chain s
  suffices hv : ∃ v : Σ P Q : Collage M, (sHom P Q).obj d, v.1 = liftObj e a ∧
      v.2.1 = liftObj e b ∧ descSigma F x α v = chainValue T d ⟨a, b, s⟩ ∧
      ∀ (i j : Fin (n + 1)) (h : i ≤ j), a = ULift.up i.castSucc → b = ULift.up j.castSucc →
        v = ⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩ by
    obtain ⟨⟨P, Q, p⟩, rfl, rfl, hp, hp'⟩ := hv
    refine ⟨p, ⟨hp, hp'⟩, fun q hq => ?_⟩
    have key : (⟨liftObj e a, liftObj e b, q⟩ : Σ P Q : Collage M, (sHom P Q).obj d) =
        ⟨liftObj e a, liftObj e b, p⟩ := by
      obtain ⟨b⟩ := b
      induction b using Fin.lastCases with
      | last =>
        refine eq_of_descSigma_eq F x α hmono rfl rfl ?_ (hq.1.trans hp.symm)
        change ¬ IsBase (liftObj e (ULift.up (Fin.last (n + 1))))
        rw [liftObj_last]
        exact id
      | cast j =>
        obtain ⟨a⟩ := a
        induction a using Fin.lastCases with
        | last => exact absurd hab (Fin.castSucc_lt_last j).not_ge
        | cast i =>
          exact (hq.2 i j (Fin.castSucc_le_castSucc_iff.1 hab) rfl rfl).trans
            (hp' i j (Fin.castSucc_le_castSucc_iff.1 hab) rfl rfl).symm
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 key).2)).2
  obtain ⟨b⟩ := b
  obtain ⟨a⟩ := a
  induction b using Fin.lastCases with
  | cast j =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (Fin.castSucc_lt_last j).not_ge
    | cast i =>
      have h : i ≤ j := Fin.castSucc_le_castSucc_iff.1 hab
      refine ⟨⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩, (liftObj_castSucc e i).symm,
        (liftObj_castSucc e j).symm, (hbase i j h d s).symm, fun i' j' _ hi hj => ?_⟩
      obtain rfl : i = i' := Fin.castSucc_injective _ (congrArg ULift.down hi)
      obtain rfl : j = j' := Fin.castSucc_injective _ (congrArg ULift.down hj)
      rfl
  | last =>
    induction a using Fin.lastCases with
    | last =>
      refine ⟨⟨tip, tip, PUnit.unit⟩, (liftObj_last e).symm, (liftObj_last e).symm, ?_,
        fun i j _ hi _ => absurd (congrArg ULift.down hi) (Fin.castSucc_lt_last i).ne'⟩
      refine Eq.trans ?_ (congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj d))
        ((congrArg ((T.map _ _).app d) (Chains.eq_id s)).trans (map_app_id T _ d))).symm
      exact (congrArg (fun p => (⟨x, x, p⟩ : Σ P Q : C, (sHom P Q).obj d))
        (constSimplex_id x d)).trans
        (congrArg (fun z => (⟨z, z, sId z d⟩ : Σ P Q : C, (sHom P Q).obj d)) htip.symm)
    | cast i =>
      have hi : F.obj (e.obj i) = T.obj ⟨ULift.up i.castSucc⟩ :=
        (congrArg Sigma.fst (hbase i i le_rfl d (Chains.id _ d))).symm
      obtain ⟨q, hq⟩ : ∃ q : (sHom (F.obj (e.obj i)) x).obj d,
          chainValue T d ⟨_, _, s⟩ = ⟨_, _, q⟩ := by
        rw [hi, ← htip]
        exact ⟨_, rfl⟩
      obtain ⟨m, rfl⟩ := hfull _ d q fun k => by
        obtain ⟨m, hm⟩ := exists_eq_app_path F x α hα hbase hedge
          ((Chains _ _).map (SimplexCategory.const ⦋0⦌ d.unop k).op s)
        refine ⟨m, ?_⟩
        let θ := (SimplexCategory.const ⦋0⦌ d.unop k).op
        have hn : chainValue T (op ⦋0⦌) ⟨_, _, (Chains _ _).map θ s⟩ = ⟨_, _, (sHom _ _).map θ
            ((T.map ⟨ULift.up.{v} i.castSucc⟩ ⟨ULift.up.{v} (Fin.last (n + 1))⟩).app d s)⟩ :=
          congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q) _⦋0⦌))
            (NatTrans.naturality_apply
              (T.map ⟨ULift.up.{v} i.castSucc⟩ ⟨ULift.up.{v} (Fin.last (n + 1))⟩) θ s)
        have h := hm.symm.trans (hn.trans (sigma_sHom_map θ hq))
        exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
      exact ⟨⟨base (e.obj i), tip, m⟩, (liftObj_castSucc e i).symm, (liftObj_last e).symm,
        hq.symm, fun _ j _ _ hj => absurd (congrArg ULift.down hj) (Fin.castSucc_lt_last j).ne'⟩

include hα in
/-- Such a simplicial functor is the image of one to the collage whose chain is `e`. -/
theorem exists_lift (hmono : ∀ a, Mono (α a))
    (hfull : ∀ (a : E) (d : SimplexCategoryᵒᵖ) (p : (sHom (F.obj a) x).obj d),
      (∀ i : Fin (d.unop.len + 1), (sHom (F.obj a) x).map
        (SimplexCategory.const ⦋0⦌ d.unop i).op p ∈ Set.range ((α a).app _)) →
          p ∈ Set.range ((α a).app d))
    (hbase : ∀ (i j : Fin (n + 1)) (h : i ≤ j) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)).obj d),
      chainValue T d ⟨_, _, s⟩ =
        descSigma F x α ⟨base (e.obj i), base (e.obj j), e.map (homOfLE h)⟩)
    (htip : T.obj ⟨ULift.up (Fin.last (n + 1))⟩ = x)
    (hedge : ∀ c : Fin (n + 1), ∃ m : (M.obj (op (e.obj c))) _⦋0⦌,
      chainValue T (op ⦋0⦌) ⟨_, _, Chains.edge (ULift.up.{v} c.castSucc)
        (ULift.up.{v} (Fin.last (n + 1))) (Fin.le_last _) _⟩ =
          ⟨F.obj (e.obj c), x, (α (e.obj c)).app _ m⟩) :
    ∃ S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M),
      S.obj ⟨ULift.up (Fin.last (n + 1))⟩ = tip ∧ IsChainOf S e ∧
        S.comp SSet (desc F x α hα) = T := by
  choose app happ huniq using fun a b d (s : (Chains a b).obj d) =>
    existsUnique_isLiftValue F x α hα hmono hfull hbase htip hedge s
  let D : Diagram (liftObj (M := M) e) :=
    { app := app
      app_map := fun a b d d' θ s => (huniq a b d' _ _ ⟨by
        refine Eq.trans ?_ ((sigma_sHom_map θ (happ a b d s).1).trans
          (congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj d'))
            (NatTrans.naturality_apply (T.map _ _) θ s).symm))
        exact congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj d'))
          (descApp_map F x α θ (app a b d s)).symm,
        fun i j h hi hj => sigma_sHom_map θ ((happ a b d s).2 i j h hi hj)⟩).symm
      app_id := fun a d => (huniq a a d _ _ ⟨by
        refine (congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj d))
          (congrArg (fun φ => φ.app d PUnit.unit) ((desc F x α hα).map_id _))).trans ?_
        refine Eq.trans ?_ (congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj d))
          (map_app_id T a d)).symm
        exact congrArg (fun z => (⟨z, z, sId z d⟩ : Σ P Q : C, (sHom P Q).obj d))
          (congrArg Sigma.fst (happ a a d (Chains.id a d)).1),
        fun i j h hi hj => by
          obtain rfl : i = j :=
            Fin.castSucc_injective _ (congrArg ULift.down (hi.symm.trans hj))
          refine (congrArg (fun z => (⟨z, z, sId z d⟩ : Σ P Q : Collage M, (sHom P Q).obj d))
            ((congrArg (liftObj e) hi).trans (liftObj_castSucc e i))).trans ?_
          refine congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : Collage M, (sHom P Q).obj d)) ?_
          exact ((baseHom_sId (X := base (e.obj i)) trivial d).trans (e.map_id i).symm)⟩).symm
      app_comp := fun a c b d s t => (huniq a b d _ _ ⟨by
        refine (congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj d))
          (descApp_compApp F x α hα (app a c d s) (app c b d t))).trans ?_
        refine (sigma_sComp (happ a c d s).1 (happ c b d t).1).trans ?_
        exact congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : C, (sHom P Q).obj d))
          (map_app_comp T s t).symm,
        fun i j h hi hj => by
          subst hi hj
          obtain ⟨c⟩ := c
          obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 fun hc : c = Fin.last (n + 1) =>
            absurd (hc ▸ (Chains.le_of_chain (a := ULift.up.{v} c)
              (b := ULift.up.{v} j.castSucc) t : c ≤ j.castSucc)) (Fin.castSucc_lt_last j).not_ge
          have h₁ : i ≤ l := Fin.castSucc_le_castSucc_iff.1 (Chains.le_of_chain
            (a := ULift.up.{v} i.castSucc) (b := ULift.up.{v} l.castSucc) s)
          have h₂ : l ≤ j := Fin.castSucc_le_castSucc_iff.1 (Chains.le_of_chain
            (a := ULift.up.{v} l.castSucc) (b := ULift.up.{v} j.castSucc) t)
          refine (sigma_sComp ((happ _ _ d s).2 i l h₁ rfl rfl)
            ((happ _ _ d t).2 l j h₂ rfl rfl)).trans ?_
          refine congrArg (fun p => (⟨_, _, p⟩ : Σ P Q : Collage M, (sHom P Q).obj d)) ?_
          exact (e.map_comp (homOfLE h₁) (homOfLE h₂)).symm⟩).symm }
  refine ⟨D.toFunctor, liftObj_last e, fun i j h d s => (happ _ _ d s).2 i j h rfl rfl, ?_⟩
  exact enrichedFunctor_ext_of_sigma fun a b d s => (happ _ _ d s).1

end lift

/-- The value of an edge to the tip is in the image. -/
theorem exists_descSigma_eq {d : SimplexCategoryᵒᵖ} : ∀ {X Y : Collage M} (hX : IsBase X),
    Y = tip → ∀ p : (sHom X Y).obj d, ∃ m,
      descSigma F x α ⟨X, Y, p⟩ = ⟨F.obj (baseObj X hX), x, (α _).app d m⟩ := by
  rintro (a | _) Y hX rfl p
  · exact ⟨p, rfl⟩
  · exact hX.elim

/-- The chain of a simplex of the base change gives its values away from the last vertex. -/
theorem chainValue_of_mem_sliceBaseChange {d : SimplexCategoryᵒᵖ}
    (p : (sliceBaseChange F x : SSet.{max u v}).obj d) {i j : Fin (d.unop.len + 1)} (h : i ≤ j)
    (k : SimplexCategoryᵒᵖ)
    (s : (Chains (ULift.up.{v} i.castSucc) (ULift.up.{v} j.castSucc)).obj k) :
    chainValue (show EnrichedFunctor SSet.{v} (SimplicialThickening
        (ULift.{v} (Fin (d.unop.len + 2)))) C from p.1.2.1) k ⟨_, _, s⟩ =
      descSigma F x α (d := k)
        ⟨base (p.1.1.obj i), base (p.1.1.obj j), p.1.1.map (homOfLE h)⟩ := by
  let n := d.unop.len
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) C := p.1.2.1
  let ι : ULift.{v} (Fin (n + 1)) →o ULift.{v} (Fin (n + 2)) :=
    (SSet.overVertex.initialFace d.unop).toOrderHom.uliftMap
  let r : ULift.{v} (Fin (n + 2)) →o ULift.{v} (Fin (n + 1)) :=
    ⟨fun a => ⟨⟨min a.down.1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩,
      fun _ _ hab => Fin.mk_le_mk.2 (min_le_min_right n hab)⟩
  have hr : ∀ c : Fin (n + 1), r (ULift.up c.castSucc) = ULift.up c := fun c =>
    ULift.ext _ _ (Fin.ext (min_eq_left (Fin.is_le c)))
  have hfix : ∀ a : ULift.{v} (Fin (n + 2)), a ≤ ULift.up j.castSucc → ι (r a) = a := fun a ha =>
    ULift.ext _ _ (Fin.ext (min_eq_left ((Fin.val_le_of_le ha).trans (Fin.is_le j))))
  refine (congrArg (chainValue T k) (Chains.sigma_mk_eq s (Chains.push ι (Chains.push r s))
    (hfix _ (ULift.up_le.2 (Fin.castSucc_le_castSucc_iff.2 h))) (hfix _ le_rfl) fun l => ?_)
      ).symm.trans ?_
  · rw [Chains.push_obj, Chains.push_obj, Set.image_image]
    exact (Set.image_congr fun a ha => hfix a ((s.obj l).le_right a ha)).trans (Set.image_id' _)
  refine (chainValue_map T (SSet.overVertex.initialFace d.unop) k (Chains.push r s)).symm.trans ?_
  refine (congrArg (fun S => chainValue S k ⟨_, _, Chains.push r s⟩) p.2.symm).trans ?_
  have key : ∀ (i' j' : Fin (n + 1)), i' = i → j' = j → ∀ h' : i' ≤ j',
      descSigma F x α (d := k) ⟨base (p.1.1.obj i'), base (p.1.1.obj j'),
        p.1.1.map (homOfLE h')⟩ = descSigma F x α (d := k)
          ⟨base (p.1.1.obj i), base (p.1.1.obj j), p.1.1.map (homOfLE h)⟩ := by
    rintro i' j' rfl rfl h'
    rfl
  refine Eq.trans ?_ (key _ _ (congrArg ULift.down (hr i)) (congrArg ULift.down (hr j))
    (r.monotone (ULift.up_le.2 (Fin.castSucc_le_castSucc_iff.2 h))))
  exact congrArg (fun q => (⟨_, _, q⟩ : Σ P Q : C, (sHom P Q).obj k))
    (constMap_app _ ⟨r _⟩ ⟨r _⟩ (r.monotone (Fin.castSucc_le_castSucc_iff.2 h)) k
      (Chains.push r s))

/-- The last vertex of a simplex of the slice over `x` is `x`. -/
theorem obj_last_eq {d : SimplexCategoryᵒᵖ} (σ : (SSet.overVertex (vertexOf x)).obj d) :
    (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 2)))) C
      from σ.1).obj ⟨ULift.up (Fin.last _)⟩ = x :=
  congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C =>
    S.obj ⟨ULift.up 0⟩) σ.2

/-- The edges to the last vertex of a simplex of the base change whose vertices are among
`coneVertices`. -/
theorem exists_edge_eq {d : SimplexCategoryᵒᵖ} (p : (sliceBaseChange F x : SSet.{max u v}).obj d)
    (hp : p ∈ (InfinityCat.fullSubcomplex _ (coneVertices F x α)).obj d)
    (c : Fin (d.unop.len + 1)) :
    ∃ m : (M.obj (op (p.1.1.obj c))) _⦋0⦌,
      chainValue (show EnrichedFunctor SSet.{v} (SimplicialThickening
        (ULift.{v} (Fin (d.unop.len + 2)))) C from p.1.2.1) (op ⦋0⦌)
        ⟨_, _, Chains.edge (ULift.up.{v} c.castSucc) (ULift.up.{v} (Fin.last (d.unop.len + 1)))
          (Fin.le_last _) _⟩ = ⟨F.obj (p.1.1.obj c), x, (α (p.1.1.obj c)).app _ m⟩ := by
  obtain ⟨m, hm⟩ := hp (SimplexCategory.const ⦋0⦌ d.unop c)
  refine ⟨m, Eq.trans ?_ hm⟩
  let g := SSet.overVertex.extendLast (SimplexCategory.const ⦋0⦌ d.unop c)
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 2)))) C :=
    p.1.2.1
  refine Eq.trans (congrArg (chainValue T (op ⦋0⦌)) ?_).symm (chainValue_map T g (op ⦋0⦌) _).symm
  have h₀ : g.toOrderHom.uliftMap (ULift.up.{v} 0) = ULift.up.{v} c.castSucc :=
    ULift.ext _ _ (SSet.overVertex.extendLast_castSucc _ (0 : Fin 1))
  have h₁ : g.toOrderHom.uliftMap (ULift.up.{v} 1) = ULift.up.{v} (Fin.last _) :=
    ULift.ext _ _ (SSet.overVertex.extendLast_last _)
  refine Chains.sigma_mk_eq _ _ h₀ h₁ fun k => ?_
  rw [Chains.push_obj, Chains.edge_obj, Chains.edge_obj, Set.image_pair, h₀, h₁]

/-- A cone is a simplicial functor to the collage ending at the tip, with base objects before. -/
theorem exists_cone {d : SimplexCategoryᵒᵖ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 2))))
      (Collage M))
    (hlast : S.obj ⟨ULift.up (Fin.last _)⟩ = tip) {e : ComposableArrows E d.unop.len}
    (he : IsChainOf S e) :
    ∃ σ : (coneSpace M : SSet.{max u v}).obj d, σ.1.1 = S := by
  have hv : (SimplicialNerve (Collage M)).map
      (SimplexCategory.const ⦋0⦌ ⦋d.unop.len + 1⦌ (Fin.last _)).op S = tipVertex M :=
    (eq_ofNerve_zero _).trans
      (congrArg (fun t => (ofNerve (Collage M)).app (op ⦋0⦌) (nerveEquiv.symm t)) hlast)
  refine ⟨⟨⟨S, hv⟩, fun i => ?_⟩, rfl⟩
  have h : S.obj ⟨ULift.up i.castSucc⟩ = base (e.obj i) :=
    congrArg Sigma.fst (he i i le_rfl (op ⦋0⦌) (Chains.id _ _))
  exact h.symm ▸ trivial

include hα in
/-- **The image of the cone space is full on its vertices.** -/
theorem range_coneToBaseChange (hmono : ∀ a, Mono (α a))
    (hfull : ∀ (a : E) (d : SimplexCategoryᵒᵖ) (p : (sHom (F.obj a) x).obj d),
      (∀ i : Fin (d.unop.len + 1), (sHom (F.obj a) x).map
        (SimplexCategory.const ⦋0⦌ d.unop i).op p ∈ Set.range ((α a).app _)) →
          p ∈ Set.range ((α a).app d)) :
    SSet.Subcomplex.range (coneToBaseChange F x α hα) =
      InfinityCat.fullSubcomplex _ (coneVertices F x α) := by
  refine Subfunctor.ext (funext fun d => Set.ext fun p => ⟨?_, fun hp => ?_⟩)
  · rintro ⟨σ, rfl⟩ g
    rw [← NatTrans.naturality_apply]
    let τ := (coneSpace M : SSet.{max u v}).map g.op σ
    exact exists_descSigma_eq F x α (τ.2 0) (tip_of_vertex τ.1) _
  · obtain ⟨S, hlast, hS, hST⟩ := exists_lift F x α hα hmono hfull (e := p.1.1)
      (fun i j h k s => chainValue_of_mem_sliceBaseChange F x α p h k s) (obj_last_eq x p.1.2)
      (exists_edge_eq F x α p hp)
    obtain ⟨σ, rfl⟩ := exists_cone S hlast hS
    exact ⟨σ, Subtype.ext (Prod.ext ((isChainOf_chainArrows _ σ.2).eq hS) (Subtype.ext hST))⟩

include hα in
/-- **The map out of the cone space is a monomorphism.** -/
theorem mono_coneToBaseChange (hmono : ∀ a, Mono (α a)) : Mono (coneToBaseChange F x α hα) := by
  have : ∀ d, Mono ((coneToBaseChange F x α hα).app d) := fun d => by
    refine (mono_iff_injective _).2 fun σ σ' h => Subtype.ext (Subtype.ext ?_)
    have he : chainArrows (n := d.unop.len) σ.1.1 σ.2 = chainArrows σ'.1.1 σ'.2 :=
      congrArg (fun z => z.1.1) h
    let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 2))))
      (Collage M) := σ.1.1
    let S' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 2))))
      (Collage M) := σ'.1.1
    have hd : S.comp SSet (desc F x α hα) = S'.comp SSet (desc F x α hα) :=
      congrArg (fun z => z.1.2.1) h
    have hc : IsChainOf S' (chainArrows (n := d.unop.len) S σ.2) :=
      he ▸ isChainOf_chainArrows S' σ'.2
    have hobj : ∀ a, S.obj ⟨a⟩ = S'.obj ⟨a⟩ := fun ⟨a⟩ => by
      induction a using Fin.lastCases with
      | last => exact (tip_of_vertex σ.1).trans (tip_of_vertex σ'.1).symm
      | cast i =>
        exact congrArg Sigma.fst
          ((isChainOf_chainArrows S σ.2 i i le_rfl (op ⦋0⦌) (Chains.id _ _)).trans
            (hc i i le_rfl (op ⦋0⦌) (Chains.id _ _)).symm)
    refine enrichedFunctor_ext_of_sigma fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ k s => ?_
    induction b using Fin.lastCases with
    | last =>
      refine eq_of_descSigma_eq F x α hmono (hobj _) (hobj _) ?_
        (congrArg (fun R => chainValue R k ⟨_, _, s⟩) hd)
      exact fun hb => (isBase_iff_ne_last σ _).1 hb rfl
    | cast j =>
      induction a using Fin.lastCases with
      | last =>
        exact absurd (Chains.le_of_chain (a := ULift.up.{v} (Fin.last (d.unop.len + 1)))
          (b := ULift.up.{v} j.castSucc) (d := k) s) (Fin.castSucc_lt_last j).not_ge
      | cast i =>
        have h : i ≤ j := Fin.castSucc_le_castSucc_iff.1 (Chains.le_of_chain
          (a := ULift.up.{v} i.castSucc) (b := ULift.up.{v} j.castSucc) (d := k) s)
        exact (isChainOf_chainArrows S σ.2 i j h k s).trans (hc i j h k s).symm
  exact NatTrans.mono_of_mono_app _

/-- The vertex of the base change given by an object and a map to `x`. -/
def sliceVertex (e : E) (φ : F.obj e ⟶ x) : (sliceBaseChange F x : SSet.{max u v}) _⦋0⦌ :=
  ⟨(nerveEquiv.symm e, ⟨(ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ φ), by
    refine (NatTrans.naturality_apply (ofNerve C)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op (ComposableArrows.mk₁ φ)).symm.trans ?_
    exact congrArg ((ofNerve C).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)⟩), by
    refine Eq.trans (congrArg ((ofNerve C).app (op ⦋0⦌)) ?_)
      (NatTrans.naturality_apply (ofNerve C) (SSet.overVertex.initialFace ⦋0⦌).op
        (ComposableArrows.mk₁ φ))
    exact ComposableArrows.ext₀ rfl⟩

/-- Every vertex of the base change is one of an object and a map to `x`. -/
theorem exists_sliceVertex (p : (sliceBaseChange F x : SSet.{max u v}) _⦋0⦌) :
    ∃ (e : E) (φ : F.obj e ⟶ x), p = sliceVertex F x e φ := by
  obtain ⟨⟨c, σ⟩, hc⟩ := p
  have h₀ : (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C
      from σ.1).obj ⟨⟨0⟩⟩ = F.obj (c.obj 0) :=
    (congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C =>
      S.obj ⟨⟨0⟩⟩) hc).symm
  have h₁ := obj_last_eq x σ
  have key : ∀ {P Q : C} (f : P ⟶ Q) (hP : P = F.obj (c.obj 0)) (hQ : Q = x),
      ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ f) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (eqToHom hP.symm ≫ f ≫ eqToHom hQ)) := by
    rintro P Q f rfl rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  refine ⟨c.obj 0, eqToHom h₀.symm ≫ (underlying (show EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin 2))) C from σ.1)).map
        (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫ eqToHom h₁,
    Subtype.ext (Prod.ext (nerveEquiv.symm_apply_apply c).symm (Subtype.ext ?_))⟩
  exact (eq_ofOrderFunctor_mk₁ _).trans (key _ h₀ h₁)

/-- A vertex `(e, φ)` is among `coneVertices` when `φ` is a vertex in the image of `α e`. -/
theorem mem_coneVertices_iff (e : E) (φ : F.obj e ⟶ x) :
    sliceVertex F x e φ ∈ coneVertices F x α ↔
      homEquiv' (F.obj e) x φ ∈ Set.range ((α e).app (op ⦋0⦌)) := by
  have key : chainValue (show EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin (0 + 2)))) C from (sliceVertex F x e φ).1.2.1) (op ⦋0⦌)
        ⟨_, _, Chains.edge (ULift.up 0) (ULift.up 1) (by simp) _⟩ =
      ⟨F.obj e, x, homEquiv' (F.obj e) x φ⟩ :=
    congrArg (fun q => (⟨F.obj e, x, q⟩ : Σ P Q : C, (sHom P Q) _⦋0⦌))
      ((constMap_app (down.{v} 1 ⋙ ComposableArrows.mk₁ φ) ⟨ULift.up 0⟩ ⟨ULift.up 1⟩
        (ULift.up_le.2 (Fin.zero_le (1 : Fin 2))) _ _).trans (constSimplex_zero φ))
  refine exists_congr fun m => ?_
  refine (Eq.congr_left key).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2).symm
  · exact congrArg (fun q => (⟨F.obj e, x, q⟩ : Σ P Q : C, (sHom P Q) _⦋0⦌)) h.symm

end Collage

end CoherentNerve
