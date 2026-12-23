/-
The infinity-categories underlying the rows of the category of operators.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# The infinity-categories underlying the rows of the category of operators

The row of chains of `l` 2-cells of the category of operators of finitely cocomplete linear
categories lies over the nerve of pointed finite sets.  Its underlying infinity-category, the fibre
over `{*, 1}`, is the Duskin nerve of the bicategory of chains of right exact functors: a simplex of
the fibre has one-member families as objects and operations over the identity as 1-cells, and these
are categories and right exact functors.

* `ComparisonTheorems.TCPresentation.RexOp.oneFunctor`: right exact functors as operations.
* `ComparisonTheorems.TCPresentation.oneDiagram`: diagrams of categories as diagrams of families.
* `ComparisonTheorems.TCPresentation.toUnderlying`, `ComparisonTheorems.TCPresentation.isIso_toUnderlying`: the
  isomorphism with the underlying infinity-category.
-/

open CategoryTheory CategoryTheory.Limits Simplicial SSet Opposite
open InfinityCat Published2.DuskinNerve

universe u w

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k]

namespace RexOp

variable (C D : RexCat.{w, w, w + 1} k)

/-- The right exact functors between two categories as operations between their one-member
families. -/
@[simps]
def oneFunctor : (C ⟶ D) ⥤ (one C ⟶ one D) where
  obj F := ⟨(𝟙 _, Functor.pi fun _ => F.functor), fun j => by
    refine ⟨Pi.eval (fun i : {i : Fin 1 // some i = some j} => (C : Type _)) ⟨j, rfl⟩ ⋙ F.functor,
      fun i x => ?_, rfl⟩
    obtain rfl : i = ⟨j, rfl⟩ := Subsingleton.elim _ _
    have h : (PrTensor.single x ⟨j, rfl⟩ ⋙ Pi.eval _ ⟨j, rfl⟩) ⋙ F.functor = F.functor :=
      congrArg (· ⋙ F.functor) (PrTensor.single_comp_eval_self x ⟨j, rfl⟩)
    exact (congrArg (TensorCat.rexFunctors k _ _) h).mpr
      ⟨F.additive, F.linear, F.preservesFiniteColimits⟩⟩
  map η := ⟨NatTrans.pi fun _ => η, rfl⟩

end RexOp

variable {K : SSet.{u}} {l : SimplexCategory}

/-- The chains of right exact functors between two categories as chains of operations between their
one-member families. -/
abbrev oneChain (l : SimplexCategory) (C D : RexCat.{w, w, w + 1} k) :
    (Fin (l.len + 1) ⥤ (C ⟶ D)) ⥤ (Fin (l.len + 1) ⥤ (RexOp.one C ⟶ RexOp.one D)) :=
  (Functor.whiskeringRight _ _ _).obj (RexOp.oneFunctor C D)

/-- The diagram of one-member families that a diagram of categories gives. -/
def oneDiagram (X : Diagram K (Chains (RexCat.{w, w, w + 1} k) l)) :
    Diagram K (Chains (RexOp k) l) where
  obj x := RexOp.one (X.obj x).as
  map e := (oneChain l _ _).obj (X.map e)
  comp t := (oneChain l _ _).mapIso (X.comp t)
  map_id x := congrArg (oneChain l _ _).obj (X.map_id x)
  comp_idComp e := (congrArg (oneChain l _ _).map (X.comp_idComp e)).trans
    (((oneChain l _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (oneChain l _ _) _)))
  comp_compId e := (congrArg (oneChain l _ _).map (X.comp_compId e)).trans
    (((oneChain l _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (oneChain l _ _) _)))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    congrArg (oneChain l _ _).map (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

/-- The operations between one-member families determine the right exact functors. -/
theorem RexOp.oneFunctor_obj_injective {C D : RexCat.{w, w, w + 1} k} :
    Function.Injective (RexOp.oneFunctor C D).obj := by
  intro F G h
  have h₁ : F.functor = G.functor := congrArg
    (fun f : RexOp.one C ⟶ RexOp.one D => (Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1))) ⋙
      f.functor ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0) h
  obtain ⟨⟨F⟩⟩ := F
  obtain ⟨⟨G⟩⟩ := G
  obtain rfl : F = G := h₁
  rfl

/-- Natural transformations are determined by the transformations of operations. -/
instance faithful_oneFunctor (C D : RexCat.{w, w, w + 1} k) :
    (RexOp.oneFunctor C D).Faithful where
  map_injective {F G _ _} h := NatTrans.ext (funext fun c =>
    congrArg (fun α : (RexOp.oneFunctor C D).obj F ⟶ (RexOp.oneFunctor C D).obj G =>
      α.natTrans.app (fun _ => c) (0 : Fin 1)) h)

/-- The transformations of operations are natural transformations. -/
instance full_oneFunctor (C D : RexCat.{w, w, w + 1} k) : (RexOp.oneFunctor C D).Full where
  map_surjective {F G} η := by
    refine ⟨({ app := fun c => η.natTrans.app (fun _ => c) (0 : Fin 1)
               naturality := fun c d f =>
                congrFun (η.natTrans.naturality (fun _ => f)) (0 : Fin 1) } :
                  F.functor ⟶ G.functor), ?_⟩
    refine RexOp.hom₂_ext (NatTrans.ext (funext fun x => funext fun i => ?_))
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    obtain ⟨c, rfl⟩ : ∃ c : C, x = fun _ => c := ⟨x (0 : Fin 1), funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      rfl⟩
    rfl

/-- The operations between one-member families that send the index to the index are right exact
functors. -/
theorem RexOp.exists_oneFunctor_obj_eq {C D : RexCat.{w, w, w + 1} k}
    (f : RexOp.one C ⟶ RexOp.one D) (hf : f.index = 𝟙 _) :
    ∃ F, (RexOp.oneFunctor C D).obj F = f := by
  have hf' (i : Fin 1) : f.index i = some (0 : Fin 1) :=
    (congrFun hf i).trans (congrArg some (Subsingleton.elim _ _))
  have h := RexOp.Hom.rexFunctors_toFunctor f (hf' 0)
  let F : C ⟶ D :=
    { functor := RexOp.Hom.toFunctor f
      additive := h.1
      linear := h.2.1
      preservesFiniteColimits := h.2.2 }
  have e : (RexOp.oneFunctor C D).obj F = RexOp.Hom.ofFunctor (RexOp.Hom.toFunctor f) h :=
    RexOp.Hom.eq_of_multi_eq (fun i => congrArg some (Subsingleton.elim _ _)) (fun _ => rfl) rfl
  exact ⟨F, e.trans (RexOp.Hom.ofFunctor_toFunctor f (hf' 0))⟩

/-- A functor whose objects are images of objects under a fully faithful functor factors through
it. -/
theorem exists_comp_eq {A B E : Type*} [Category A] [Category B] [Category E] (Φ : B ⥤ E) [Φ.Full]
    [Φ.Faithful] (G : A ⥤ E) (h : ∀ a, ∃ b, Φ.obj b = G.obj a) : ∃ F : A ⥤ B, F ⋙ Φ = G := by
  obtain ⟨obj, map, h₁, h₂⟩ := G
  choose F hF using h
  obtain rfl : (fun a => Φ.obj (F a)) = obj := funext hF
  dsimp at h₁ h₂
  refine ⟨{ obj := F
            map := fun f => Φ.preimage (map f)
            map_id := fun a => Φ.map_injective (by rw [Φ.map_preimage, h₁, Φ.map_id])
            map_comp := fun f g => Φ.map_injective (by
              rw [Φ.map_preimage, h₂, Φ.map_comp, Φ.map_preimage, Φ.map_preimage]) }, ?_⟩
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by simp

/-- Composition with a faithful functor that is injective on objects is injective. -/
theorem comp_injective {A B E : Type*} [Category A] [Category B] [Category E] (Φ : B ⥤ E)
    [Φ.Faithful] (hΦ : Function.Injective Φ.obj) :
    Function.Injective fun F : A ⥤ B => F ⋙ Φ := by
  intro F G h
  have h₁ (a : A) : F.obj a = G.obj a := hΦ (Functor.congr_obj h a)
  have h₂ {a b : A} (f : a ⟶ b) : Φ.map (F.map f) ≍ Φ.map (G.map f) :=
    (Functor.congr_hom h f).heq.trans (by simp)
  obtain ⟨obj, map, _, _⟩ := F
  obtain ⟨obj', map', _, _⟩ := G
  obtain rfl : obj = obj' := funext h₁
  obtain rfl : @map = @map' := funext fun _ => funext fun _ => funext fun f =>
    Φ.map_injective (eq_of_heq (h₂ f))
  rfl

/-- A diagram of categories is determined by the diagram of one-member families. -/
theorem oneDiagram_injective :
    Function.Injective (oneDiagram (k := k) (K := K) (l := l)) := by
  intro X Y h
  have h₀ (x : K _⦋0⦌) : X.obj x = Y.obj x := by
    have h := congrArg (fun Z : Diagram K (Chains (RexOp k) l) => (Z.obj x).as) h
    exact congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1)
  have h₁ {x y : K _⦋0⦌} (e : Edge x y) : (oneDiagram X).map e ≍ (oneDiagram Y).map e := by rw [h]
  have h₂ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) : (oneDiagram X).comp t ≍ (oneDiagram Y).comp t := by rw [h]
  clear h
  obtain ⟨obj, map, comp, _, _, _, _⟩ := X
  obtain ⟨obj', map', comp', _, _, _, _⟩ := Y
  obtain rfl : obj = obj' := funext h₀
  obtain rfl : @map = @map' := funext fun _ => funext fun _ => funext fun e =>
    comp_injective _ RexOp.oneFunctor_obj_injective (eq_of_heq (h₁ e))
  obtain rfl : @comp = @comp' := by
    funext _ _ _ _ _ _ t
    exact (oneChain l _ _).mapIso_injective (eq_of_heq (h₂ t))
  rfl

/-- A faithful functor reflects the equality of a morphism with the composite of another one with an
identity. -/
theorem eq_eqToHom_comp_of_map {A B : Type*} [Category A] [Category B] (Φ : A ⥤ B) [Φ.Faithful]
    {a b c : A} {f : a ⟶ c} {g : b ⟶ c} (h : a = b) (h' : Φ.obj a = Φ.obj b)
    (H : Φ.map f = eqToHom h' ≫ Φ.map g) : f = eqToHom h ≫ g := by
  subst h
  exact Φ.map_injective (by simpa using H)

/-- A diagram of one-member families and operations over the identity comes from a diagram of
categories. -/
theorem exists_oneDiagram_eq (Y : Diagram K (Chains (RexOp.{w} k) l))
    (h₀ : ∀ x, (Y.obj x).as.size = 1)
    (h₁ : ∀ {x y : K _⦋0⦌} (e : Edge x y) (i : Fin (l.len + 1)),
      RexOp.Hom.index ((Y.map e).obj i) ≍ 𝟙 (FinPtd.of.{w + 2} 1)) :
    ∃ X, oneDiagram X = Y := by
  obtain ⟨obj, map, comp, h₂, h₃, h₄, h₅⟩ := Y
  have hC (x : K _⦋0⦌) : ∃ C : RexCat.{w, w, w + 1} k, RexOp.one C = obj x := by
    have h : (obj x).as.size = 1 := h₀ x
    generalize obj x = X at h
    obtain ⟨n, X⟩ := X
    obtain rfl : n = 1 := h
    exact ⟨X 0, congrArg (Sigma.mk 1) (funext fun i => congrArg X (Subsingleton.elim _ _))⟩
  choose C hC using hC
  obtain rfl : (fun x => RexOp.one (C x)) = obj := funext hC
  have hF {x y : K _⦋0⦌} (e : Edge x y) : ∃ F, (oneChain l (C x) (C y)).obj F = map e :=
    exists_comp_eq _ (map e) fun i => RexOp.exists_oneFunctor_obj_eq _ (eq_of_heq (h₁ e i))
  choose F hF using @hF
  obtain rfl : (fun {x y} e => (oneChain l (C x) (C y)).obj (F e)) = @map :=
    funext fun _ => funext fun _ => funext fun e => hF e
  let C' : K _⦋0⦌ → Chains (RexCat.{w, w, w + 1} k) l := C
  let G {x y : K _⦋0⦌} (e : Edge x y) : C' x ⟶ C' y := F e
  have hα {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
      (t : Edge.CompStruct e f g) :
      ∃ α : G e ≫ G f ≅ G g, (oneChain l (C x) (C z)).mapIso α = comp t :=
    ⟨(oneChain l (C x) (C z)).preimageIso (X := G e ≫ G f) (Y := G g) (comp t),
      Iso.ext ((oneChain l (C x) (C z)).map_preimage _)⟩
  choose α hα using @hα
  obtain rfl : (fun {_ _ _ _ _ _} t => (oneChain l _ _).mapIso (α t)) = @comp := by
    funext _ _ _ _ _ _ t
    exact hα t
  refine ⟨{ obj := C'
            map := G
            comp := α
            map_id := fun x => comp_injective _ RexOp.oneFunctor_obj_injective (h₂ x)
            comp_idComp := fun e => eq_eqToHom_comp_of_map (oneChain l _ _) _ _ (h₃ e)
            comp_compId := fun e => eq_eqToHom_comp_of_map (oneChain l _ _) _ _ (h₄ e)
            comp_assoc := fun t₀ t₁ t₂ t₃ s i₀ i₁ i₂ i₃ => (oneChain l _ _).map_injective
              (h₅ t₀ t₁ t₂ t₃ s i₀ i₁ i₂ i₃) },
          Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl⟩

variable (k) in
/-- The row of chains of `l` 2-cells of the category of operators, over the category of pointed
finite sets. -/
abbrev rowProj (l : SimplexCategory) : duskinNerve (Chains (RexOp.{w} k) l) ⟶ NFin.{w + 2} :=
  (rowsProj (RexOp.proj k)).app (op fun _ => l)

variable (k) in
/-- The diagrams of one-member families form a map to the underlying infinity-category. -/
def toUnderlying (l : SimplexCategory) :
    duskinNerve (Chains (RexCat.{w, w, w + 1} k) l) ⟶ underlying (rowProj k l) :=
  Subcomplex.lift { app := fun _ => ↾oneDiagram } (by
    rintro n _ ⟨X, rfl⟩
    exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩)

/-- A simplex of the underlying infinity-category of a row is a diagram of one-member families and
operations over the identity. -/
theorem exists_oneDiagram_eq_of_mem {n : ℕ} (Y : Diagram (Δ[n] : SSet.{w + 2}) (Chains (RexOp k) l))
    (hY : Y ∈ (underlying (rowProj k l)).obj (op ⦋n⦌)) : ∃ X, oneDiagram X = Y := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hY
  have hs : baseString (RexOp.proj k) Y = (nerve FinPtd.{w + 2}).map f.op (NFin.pt 1) := hf.symm
  refine exists_oneDiagram_eq Y (fun x => ?_) fun {x y} e i => ?_
  · obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact congrArg ULift.down (Functor.congr_obj hs a)
  · obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have hab : a ≤ b := le_of_edge e
    obtain rfl : e = stdEdge hab := Edge.ext (stdEdge_edge e).symm
    have h : (baseString (RexOp.proj k) Y).map (homOfLE hab) ≍
        ((nerve FinPtd.{w + 2}).map f.op (NFin.pt 1) : ComposableArrows _ n).map (homOfLE hab) := by
      rw [hs]
    refine HEq.trans (heq_of_eq ?_) h
    exact (baseMap_eq (RexOp.proj k) ((Y.map (stdEdge hab)).map (homOfLE (Fin.zero_le i)))).symm

/-- The infinity-category underlying a row of the category of operators is the Duskin nerve of the
bicategory of chains of right exact functors. -/
instance isIso_toUnderlying (l : SimplexCategory) : IsIso (toUnderlying k l) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  refine ⟨fun X Y h => oneDiagram_injective (congrArg Subtype.val h), fun ⟨Y, hY⟩ => ?_⟩
  induction n using SimplexCategory.rec with
  | _ n =>
    obtain ⟨X, rfl⟩ := exists_oneDiagram_eq_of_mem Y hY
    exact ⟨X, rfl⟩

/-- The diagrams of one-member families are compatible with the restriction of chains along maps of
ordinals. -/
theorem reindex_oneDiagram {m : SimplexCategory} (f : m ⟶ l)
    (X : Diagram K (Chains (RexCat.{w, w, w + 1} k) l)) :
    Chains.reindex f (oneDiagram X) = oneDiagram (Chains.reindex f X) :=
  Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl

/-- The isomorphisms with the underlying infinity-categories are compatible with the restriction of
chains along maps of ordinals. -/
theorem toUnderlying_comp_map {l m : SimplexCategory} (f : m ⟶ l) :
    toUnderlying k l ≫ (underlying (rowProj k l)).ι ≫ (chainNerve (RexOp k)).map f.op =
      (chainNerve (RexCat.{w, w, w + 1} k)).map f.op ≫ toUnderlying k m ≫
        (underlying (rowProj k m)).ι :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun X => reindex_oneDiagram f X

end ComparisonTheorems.TCPresentation

end
