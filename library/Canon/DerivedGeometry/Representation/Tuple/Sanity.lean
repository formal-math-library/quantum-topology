import Canon.DerivedGeometry.Representation.Tuple
import Canon.DerivedGeometry.Representation.Equivariant.Sanity
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Nerve
import Canon.Models.AdditiveGroupHopf

/-!
# Tests for the operator category of complexes of comodules

Two characters multiply into their product by a map over the fold of two points, and into no
other character; over the ground field as bialgebra forgetting the coactions is full; between
different characters there is no nonzero map.  The objects over the set with one point are the
complexes of comodules.

The quasi-isomorphisms are those of Mathlib for cochain complexes of comodules.  Identities are
quasi-isomorphisms and the zero map of a character is none.  The invariant line of the
representation `(1 t; 0 1)` of the additive group is quasi-isomorphic to the complex of the
representation and its quotient, by a map that is no isomorphism, and no map back is a
quasi-isomorphism.
-/

namespace DerivedGeometry.ComoduleTupleSanity

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry.Koszul
open scoped TensorProduct

open ComoduleComplexSanity EquivariantSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A multilinear map with its set of inputs renamed. -/
def ofEq {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {p : ℕ}
    {M : Fin p → DGModule (groundAlgebra k).obj} {S T : Finset (Fin p)}
    {N : DGModule (groundAlgebra k).obj} (f : MultilinearMap φ M S N) (e : S = T) :
    MultilinearMap φ M T N where
  toFun := f.toFun
  mem' := e ▸ f.mem'
  congr' := e ▸ f.congr'
  map_add' := e ▸ f.map_add'
  map_smul' := e ▸ f.map_smul'
  d_apply' := e ▸ f.d_apply'

theorem fibre_fold (j : Fin 1) :
    (Finset.univ : Finset (Fin 2)) = fibre (FinPtd.fold.{u} 2) j := by
  ext a
  simp [mem_fibre, FinPtd.fold, Subsingleton.elim j 0]

/-- Renaming the set of inputs keeps equivariance. -/
theorem isEquivariant_ofEq {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {p : ℕ}
    {M : Fin p → ComoduleComplex k H} {S T : Finset (Fin p)} {N : ComoduleComplex k H}
    {f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule} (e : S = T)
    (hf : IsEquivariant f) : IsEquivariant (M := M) (N := N) (ofEq f e) := by
  subst e
  exact hf

variable (g g' h : H) (hg : IsGroupLikeElem k g) (hg' : IsGroupLikeElem k g')
  (hh : IsGroupLikeElem k h) (n m : ℤ)

/-- The pair of two characters. -/
noncomputable abbrev pair : ComoduleTuple k H :=
  ⟨FinPtd.of 2, twoLines g g' hg hg' n m⟩

/-- The two inputs equal to one. -/
noncomputable def ones : ∀ a, ((pair g g' hg hg' n m).obj a).toDGModule.Homog := fun a =>
  ⟨![n, m] a, (1 : k),
    show (1 : k) ∈ (if ![n, m] a = ![n, m] a then (⊤ : Submodule k k) else ⊥) by simp⟩

/-- There is a map over the fold sending a pair of generators to the generator exactly when the
target is the product character: the tensor product of characters is their product, with the
degrees added. -/
theorem exists_fold_iff :
    (∃ f : pair g g' hg hg' n m ⟶ ComoduleTuple.single (line h hh (n + m)),
      ((ComoduleTuple.forget k H).map f).indexHom = FinPtd.fold.{u} 2 ∧
        (show k from (((ComoduleTuple.forget k H).map f).maps (0 : Fin 1)).toFun
          (ones g g' hg hg' n m)) = 1) ↔ h = g * g' := by
  refine ⟨fun ⟨f, (hi : f.1.indexHom = _), hf⟩ => ?_, fun e => ?_⟩
  · have hS : fibre f.1.indexHom (0 : Fin 1) = (Finset.univ : Finset (Fin 2)) := by
      rw [hi]
      exact (fibre_fold 0).symm
    have hp : ∏ a ∈ fibre f.1.indexHom (0 : Fin 1), ![g, g'] a = g * g' :=
      (congrArg (fun s => ∏ a ∈ s, ![g, g'] a) hS).trans (Fin.prod_univ_two _)
    have e : (show k from (f.1.maps (0 : Fin 1)).toFun (ones g g' hg hg' n m)) ⊗ₜ[k] h = _ :=
      coact_of_characters (f.2 (0 : Fin 1)) (ones g g' hg hg' n m) ![g, g'] fun _ _ => rfl
    have e' : (1 : k) ⊗ₜ[k] h = (1 : k) ⊗ₜ[k] (g * g') := by
      rw [← hp]
      exact (congrArg (fun t : k => t ⊗ₜ[k] h) hf).symm.trans
        (e.trans (congrArg (fun t : k => t ⊗ₜ[k] _) hf))
    simpa using congrArg (TensorProduct.lid k H) e'
  · subst e
    exact ⟨⟨⟨𝟙 _, FinPtd.fold.{u} 2, fun j => ofEq (mulMap g g' (g * g') hg hg' hh n m)
      (fibre_fold j)⟩, fun j => isEquivariant_ofEq (M := twoLines g g' hg hg' n m) (fibre_fold j)
        ((isEquivariant_mulMap_iff g g' (g * g') hg hg' hh n m).2 rfl)⟩, rfl, one_mul 1⟩

/-- Over the ground field as bialgebra forgetting the coactions is full: the complexes of
representations of the trivial group are the complexes of vector spaces. -/
theorem forget_full_self (X Y : ComoduleTuple k k)
    (f : X.toModuleTuple ⟶ Y.toModuleTuple) :
    ∃ F : X ⟶ Y, (ComoduleTuple.forget k k).map F = f :=
  ⟨⟨f, fun j => isEquivariant_self (f.maps j)⟩, rfl⟩

/-- A character is sent to one point, and its vertex is its tuple. -/
theorem objectVertex_line (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    (ComoduleTuple.objectVertex (line g hg n)).1 =
      ComposableArrows.mk₀ (ComoduleTuple.single (line g hg n)) :=
  rfl

/-- The vertex of a complex is the one whose tuple has the complex as its only entry. -/
theorem objectVertex_eq_iff (M : ComoduleComplex k H)
    (x : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋0⦌) :
    ComoduleTuple.objectVertex M = x ↔
      (show ComposableArrows (ComoduleTuple k H) 0 from x.1).obj 0 = ⟨FinPtd.of 1, fun _ => M⟩ :=
  ⟨fun h => h ▸ rfl, fun h => Subtype.ext (ComposableArrows.ext₀ h.symm)⟩

/-- **The objects over the set with one point are the complexes of comodules**: each is the vertex
of exactly one complex. -/
theorem bijective_objectVertex :
    Function.Bijective (ComoduleTuple.objectVertex (k := k) (H := H)) := by
  refine ⟨fun M N h => congrFun (eq_of_heq
    (ComoduleTuple.mk.inj ((objectVertex_eq_iff M _).1 h)).2).symm (0 : Fin 1), fun x => ?_⟩
  have hx : ((show ComposableArrows (ComoduleTuple k H) 0 from x.1).obj 0).index.card = 1 :=
    congrArg (fun F : ComposableArrows FinPtd.{u + 1} 0 => (F.obj 0).card)
      ((vertex_mem_fibre_iff _ _ _).1 x.2)
  have key (X : ComoduleTuple k H) (hX : X.index.card = 1) :
      ∃ M, X = ⟨FinPtd.of 1, fun _ => M⟩ := by
    obtain ⟨⟨c⟩, f⟩ := X
    obtain rfl : c = 1 := hX
    exact ⟨f (0 : Fin 1), congrArg (ComoduleTuple.mk _)
      (funext fun a : Fin 1 => congrArg f (Subsingleton.elim a 0))⟩
  exact (key _ hx).imp fun M h => (objectVertex_eq_iff M x).2 h

/-- The identity of a complex is a quasi-isomorphism. -/
theorem isQuasiIso_id (M : ComoduleComplex k H) :
    ModuleTuple.IsQuasiIso ((ComoduleTuple.forget k H).map (𝟙 (ComoduleTuple.single M))) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of 1 : FinPtd.{u}))),
    fun (a : Fin 1) (j : Fin 1) hj => ?_⟩
  obtain rfl : a = j := Option.some_injective _ hj
  have hs : ∀ (n : ℤ) (u : M.toDGModule.carrier) (hu : u ∈ M.toDGModule.deg n),
      (((ComoduleTuple.forget k H).map (𝟙 (ComoduleTuple.single M))).maps a).single a n u hu = u :=
    fun n u hu => by
      change (Function.update (fun _ : Fin 1 => M.toDGModule.zeroHomog) a
        (⟨n, u, hu⟩ : M.toDGModule.Homog) a).val = u
      rw [Function.update_self]
  intro n
  refine ⟨fun y hy => ⟨y, hy, ?_⟩, fun x hx h => ?_⟩
  · exact Eq.mpr (congrArg (fun t : M.toDGModule.carrier => t ∈ M.toDGModule.boundaries n)
      (sub_eq_zero.2 (hs n y hy.1))) (zero_mem _)
  · exact Eq.mp (congrArg (fun t : M.toDGModule.carrier => t ∈ M.toDGModule.boundaries n)
      (hs n x hx.1)) h

/-- The zero map out of a complex, into a complex over the same point. -/
noncomputable def zeroMap (M N : ComoduleComplex k H) :
    ComoduleTuple.single M ⟶ ComoduleTuple.single N :=
  ⟨⟨𝟙 _, 𝟙 _, fun _ =>
    { toFun := fun _ => 0
      mem' := fun _ => zero_mem _
      congr' := fun _ => rfl
      map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
      map_smul' := fun _ _ _ _ _ => by simp
      d_apply' := fun _ => by simp }⟩, fun _ x E _ => by
    refine Eq.trans (map_zero N.toComod.coact) (Eq.symm ?_)
    exact Finset.sum_eq_zero fun c _ => TensorProduct.zero_tmul _ _⟩

/-- The zero map of a character is no quasi-isomorphism. -/
theorem not_isQuasiIso_zeroMap (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    ¬ ModuleTuple.IsQuasiIso
      ((ComoduleTuple.forget k H).map (zeroMap (line g hg n) (line g hg n))) := by
  intro h
  have h1 := (h.2 (0 : Fin 1) (0 : Fin 1) rfl n).1 (1 : k) ⟨by
    change (1 : k) ∈ (if n = n then (⊤ : Submodule k k) else ⊥)
    simp, rfl⟩
  obtain ⟨x, hx, hy⟩ := h1
  obtain ⟨y, -, hd⟩ := hy
  exact one_ne_zero (α := k) (neg_eq_zero.1 ((zero_sub (1 : k)).symm.trans hd.symm))

/-- The edge of a map of complexes is among the quasi-isomorphisms exactly when the map is one. -/
theorem mk₁_mem_quasiIsoEdges_iff {M N : ComoduleComplex k H}
    (f : ComoduleTuple.single M ⟶ ComoduleTuple.single N)
    (hf : ComposableArrows.mk₁ f ∈
      (underlying (ComoduleTuple.proj k H)).obj (Opposite.op ⦋1⦌)) :
    (⟨ComposableArrows.mk₁ f, hf⟩ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∈
      ComoduleTuple.quasiIsoEdges ↔ ModuleTuple.IsQuasiIso ((ComoduleTuple.forget k H).map f) :=
  Iff.rfl

/-- Between different characters there is no nonzero map: a map of tuples is equivariant. -/
theorem hom_line_eq_zero {g h : H} (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h)
    (hne : g ≠ h) (n : ℤ)
    (F : ComoduleTuple.Hom (ComoduleTuple.single (line g hg n))
      (ComoduleTuple.single (line h hh n))) (hF : F.1.indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{u}))
    (x : Fin 1 → (line g hg n).toDGModule.Homog) :
    (show k from (F.1.maps (0 : Fin 1)).toFun x) = 0 := by
  have hS : fibre F.1.indexHom (0 : Fin 1) = ({0} : Finset (Fin 1)) := by
    rw [hF]
    exact ModuleTuple.fibre_id (n := (FinPtd.of 1 : FinPtd.{u})) 0
  have e : (show k from (F.1.maps (0 : Fin 1)).toFun x) ⊗ₜ[k] h =
      (show k from (F.1.maps (0 : Fin 1)).toFun x) ⊗ₜ[k] g :=
    (coact_of_characters (F.2 (0 : Fin 1)) x (fun _ => g) fun _ _ => rfl).trans
      (congrArg (fun t => (show k from (F.1.maps (0 : Fin 1)).toFun x) ⊗ₜ[k] t)
        ((congrArg (fun s => ∏ _a ∈ s, g) hS).trans (Finset.prod_singleton _ _)))
  by_contra hv
  exact hne (smul_right_injective H hv (congrArg (TensorProduct.lid k H) e).symm)

/-- The projection sends a complex to the set with one point and a map of tuples to its map of
positions. -/
theorem proj_map {X Y : ComoduleTuple k H} (f : X ⟶ Y) :
    ((show ComposableArrows FinPtd.{u + 1} 1 from
      (ComoduleTuple.proj k H).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f)).hom :
        Fin X.index.card → Option (Fin Y.index.card)) = f.1.indexHom :=
  rfl

/-- A tuple lies over the pointed set of its positions. -/
theorem proj_vertex (X : ComoduleTuple k H) :
    ((show ComposableArrows FinPtd.{u + 1} 0 from
      (ComoduleTuple.proj k H).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ X)).obj 0).card =
        X.index.card :=
  rfl

/-- Restriction keeps the number of positions. -/
theorem restrict_card {H' : Type u} [CommRing H'] [Bialgebra k H'] (h : H →ₐc[k] H')
    (X : ComoduleTuple k H) :
    ((ComoduleTuple.restrict h).obj X).index.card = X.index.card :=
  rfl

/-- Restriction keeps the positions and the underlying multilinear maps. -/
theorem restrict_map_toFun {H' : Type u} [CommRing H'] [Bialgebra k H'] (h : H →ₐc[k] H')
    {X Y : ComoduleTuple k H} (f : X ⟶ Y) (j : Fin Y.index.card)
    (x : ∀ a, (X.obj a).toDGModule.Homog) :
    (((ComoduleTuple.restrict h).map f).1.maps j).toFun x = (f.1.maps j).toFun x :=
  rfl

/-- Restriction along the counit makes every coaction trivial. -/
theorem restrict_counit_coact (X : ComoduleTuple k H) (a : Fin X.index.card)
    (x : (X.obj a).toComod.carrier) :
    (((ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)).obj X).obj a).toComod.coact x =
      x ⊗ₜ[k] (1 : k) :=
  (X.obj a).toComod.counit_apply x

/-- Forgetting the coactions, a map between different characters is zero. -/
theorem forget_map_line_eq_zero {g h : H} (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h)
    (hne : g ≠ h) (n : ℤ)
    (F : ComoduleTuple.single (line g hg n) ⟶ ComoduleTuple.single (line h hh n))
    (hF : ((ComoduleTuple.forget k H).map F).indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{u}))
    (x : Fin 1 → (line g hg n).toDGModule.Homog) :
    (show k from (((ComoduleTuple.forget k H).map F).maps (0 : Fin 1)).toFun x) = 0 :=
  hom_line_eq_zero hg hh hne n F hF x

/-- A pair lies over the set with two points. -/
theorem proj_pair_card :
    ((show ComposableArrows FinPtd.{u + 1} 0 from (ComoduleTuple.proj k H).app (Opposite.op ⦋0⦌)
      (ComposableArrows.mk₀ (pair g g' hg hg' n m))).obj 0).card = 2 :=
  rfl

/-- The vertex of a character carries the character's coaction. -/
theorem objectVertex_line_coact (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    (((ComoduleTuple.objectVertex (line g hg n)).1.obj 0).obj (0 : Fin 1)).toComod.coact (1 : k) =
      (1 : k) ⊗ₜ[k] g :=
  rfl

theorem mk₁_mem_underlying {M N : ComoduleComplex k H}
    (f : ComoduleTuple.single M ⟶ ComoduleTuple.single N)
    (hf : f.1.indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{u})) :
    ComposableArrows.mk₁ f ∈
      (underlying (ComoduleTuple.proj k H)).obj (Opposite.op ⦋1⦌) :=
  ⟨(SimplexCategory.const _ _ 0).op, ComposableArrows.ext₁ rfl rfl
    ((hf.symm.trans (Category.id_comp _).symm).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm))⟩

/-- The edge of the identity of a complex is among the quasi-isomorphisms. -/
theorem id_mem_quasiIsoEdges (M : ComoduleComplex k H) :
    (⟨ComposableArrows.mk₁ (𝟙 (ComoduleTuple.single M)), mk₁_mem_underlying _ rfl⟩ :
      (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∈ ComoduleTuple.quasiIsoEdges :=
  (mk₁_mem_quasiIsoEdges_iff _ _).2 (isQuasiIso_id M)

/-- The edge of the zero map of a character is not among the quasi-isomorphisms. -/
theorem zeroMap_notMem_quasiIsoEdges (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    (⟨ComposableArrows.mk₁ (zeroMap (line g hg n) (line g hg n)), mk₁_mem_underlying _ rfl⟩ :
      (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∉ ComoduleTuple.quasiIsoEdges :=
  fun h => not_isQuasiIso_zeroMap g hg n ((mk₁_mem_quasiIsoEdges_iff _ _).1 h)

/-- Restriction along any map of bialgebras sends the character `g` to the character of its
image. -/
theorem restrict_single_line_coact {H' : Type u} [CommRing H'] [Bialgebra k H'] (f : H →ₐc[k] H')
    (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    (((ComoduleTuple.restrict f).obj (ComoduleTuple.single (line g hg n))).obj
      (0 : Fin 1)).toComod.coact (1 : k) = (1 : k) ⊗ₜ[k] f g :=
  rfl

/-- Restriction along the identity changes no coaction. -/
theorem restrict_id_coact (X : ComoduleTuple k H) (a : Fin X.index.card)
    (x : (X.obj a).toComod.carrier) :
    (((ComoduleTuple.restrict (BialgHom.id k H)).obj X).obj a).toComod.coact x =
      (X.obj a).toComod.coact x :=
  ComoduleComplexSanity.restrict_id_coact (X.obj a) x

/-- There is only one empty tuple: the unit of the tensor product is no further datum. -/
theorem eq_of_card_zero (X Y : ComoduleTuple k H) (hX : X.index.card = 0) (hY : Y.index.card = 0) :
    X = Y := by
  obtain ⟨⟨c⟩, f⟩ := X
  obtain ⟨⟨d⟩, f'⟩ := Y
  obtain rfl : c = 0 := hX
  obtain rfl : d = 0 := hY
  exact congrArg (ComoduleTuple.mk _) (funext fun a => a.elim0)

/-- The edge of a map of complexes of comodules. -/
noncomputable def fibreEdge {X Y : ComoduleTuple.Point k H} (f : X ⟶ Y) :
    (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌ :=
  (ComoduleTuple.underlyingIso k H).hom.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The quasi-isomorphisms are the maps of complexes that are quasi-isomorphisms of cochain
complexes in the abelian category of comodules. -/
theorem fibreEdge_mem_quasiIsoEdges_iff {X Y : ComoduleTuple.Point k H} (f : X ⟶ Y) :
    fibreEdge f ∈ ComoduleTuple.quasiIsoEdges ↔
      QuasiIso ((ComoduleTuple.toCochainFunctor k H).map f) :=
  ComoduleTuple.mem_quasiIsoEdges_iff _

/-- After a quasi-isomorphism, a map is a quasi-isomorphism exactly when the composite is. -/
theorem fibreEdge_comp_mem_iff {X Y Z : ComoduleTuple.Point k H} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : fibreEdge f ∈ ComoduleTuple.quasiIsoEdges) :
    fibreEdge (f ≫ g) ∈ ComoduleTuple.quasiIsoEdges ↔
      fibreEdge g ∈ ComoduleTuple.quasiIsoEdges := by
  rw [fibreEdge_mem_quasiIsoEdges_iff] at hf ⊢
  rw [fibreEdge_mem_quasiIsoEdges_iff, Functor.map_comp, quasiIso_iff_comp_left]

/-- Before a quasi-isomorphism, a map is a quasi-isomorphism exactly when the composite is. -/
theorem comp_fibreEdge_mem_iff {X Y Z : ComoduleTuple.Point k H} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : fibreEdge g ∈ ComoduleTuple.quasiIsoEdges) :
    fibreEdge (f ≫ g) ∈ ComoduleTuple.quasiIsoEdges ↔
      fibreEdge f ∈ ComoduleTuple.quasiIsoEdges := by
  rw [fibreEdge_mem_quasiIsoEdges_iff] at hg ⊢
  rw [fibreEdge_mem_quasiIsoEdges_iff, Functor.map_comp, quasiIso_iff_comp_right]

section chainMap

variable {M N : ComoduleComplex k H} (φ : M.toComod ⟶ N.toComod)
  (hφ : ∀ n, ∀ v ∈ M.deg n, Comod.Hom.toLinearMap φ v ∈ N.deg n) (hd : M.d ≫ φ = φ ≫ N.d)

/-- A map of complexes of comodules, as a map of tuples with one position. -/
noncomputable def chainMap : ComoduleTuple.single M ⟶ ComoduleTuple.single N :=
  ⟨{ algHom := 𝟙 _
     indexHom := 𝟙 _
     maps := fun j : Fin 1 =>
      have hS := ModuleTuple.fibre_id (n := (FinPtd.of 1 : FinPtd.{u})) j
      let f := MultilinearMap.proj (fun _ : Fin 1 => M.toDGModule) j _ hS
      { toFun := fun x => Comod.Hom.toLinearMap φ (x j).val
        mem' := fun x => hφ _ _ (f.mem' x)
        congr' := fun h => congrArg (Comod.Hom.toLinearMap φ) (f.congr' h)
        map_add' := fun ha x n u v hu hv =>
          (congrArg (Comod.Hom.toLinearMap φ) (f.map_add' ha x u v hu hv)).trans (map_add _ _ _)
        map_smul' := fun ha x e r hr => by
          refine (congrArg (Comod.Hom.toLinearMap φ) (f.map_smul' ha x r hr)).trans ?_
          rw [map_zsmul]
          exact congrArg _ (map_smul (Comod.Hom.toLinearMap φ) r _)
        d_apply' := fun x => by
          refine (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap hd) (x j).val).symm.trans ?_
          refine (congrArg (Comod.Hom.toLinearMap φ) (f.d_apply' x)).trans ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun a _ => map_zsmul _ _ _ } },
    fun j x E hE => by
      have h := isEquivariant_proj (M := fun _ : Fin 1 => M) j
        (ModuleTuple.fibre_id (n := (FinPtd.of 1 : FinPtd.{u})) j) x E hE
      exact (Comod.Hom.comm_apply φ _).trans ((congrArg _ h).trans (map_sum _ _ _))⟩

/-- A map of complexes is a quasi-isomorphism exactly when each cycle of the target is homologous
to the image of a cycle and only boundaries go to boundaries. -/
theorem chainMap_mem_quasiIsoEdges_iff :
    (⟨ComposableArrows.mk₁ (chainMap φ hφ hd), mk₁_mem_underlying _ rfl⟩ :
      (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∈ ComoduleTuple.quasiIsoEdges ↔
    ∀ n, (∀ y ∈ N.toDGModule.cycles n, ∃ x ∈ M.toDGModule.cycles n,
        Comod.Hom.toLinearMap φ x - y ∈ N.toDGModule.boundaries n) ∧
      ∀ x ∈ M.toDGModule.cycles n, Comod.Hom.toLinearMap φ x ∈ N.toDGModule.boundaries n →
        x ∈ M.toDGModule.boundaries n := by
  have hs (j : Fin 1) (n : ℤ) (v : M.toDGModule.carrier) (hv : v ∈ M.toDGModule.deg n) :
      ((chainMap φ hφ hd).1.maps j).single j n v hv = Comod.Hom.toLinearMap φ v := by
    change Comod.Hom.toLinearMap φ (Function.update (fun _ : Fin 1 => M.toDGModule.zeroHomog) j
      (⟨n, v, hv⟩ : M.toDGModule.Homog) j).val = _
    rw [Function.update_self]
  refine ⟨fun h n => ?_, fun h => ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of 1 : FinPtd.{u}))),
    fun (a : Fin 1) (j : Fin 1) hj n => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h.2 (0 : Fin 1) (0 : Fin 1) rfl n
    refine ⟨fun y hy => ?_, fun x hx hb => h2 x hx ?_⟩
    · obtain ⟨x, hx, hb⟩ := h1 y hy
      exact ⟨x, hx, Eq.mp (congrArg (fun t : N.toDGModule.carrier =>
        t - y ∈ N.toDGModule.boundaries n) (hs 0 n x hx.1)) hb⟩
    · exact Eq.mpr (congrArg (fun t : N.toDGModule.carrier => t ∈ N.toDGModule.boundaries n)
        (hs 0 n x hx.1)) hb
  · obtain rfl : a = j := Option.some_injective _ hj
    obtain ⟨h1, h2⟩ := h n
    refine ⟨fun (y : N.toDGModule.carrier) hy => ?_, fun x hx hb => h2 x hx ?_⟩
    · obtain ⟨x, hx, hb⟩ := h1 y hy
      exact ⟨x, hx, Eq.mpr (congrArg (fun t : N.toDGModule.carrier =>
        t - y ∈ N.toDGModule.boundaries n) (hs a n x hx.1)) hb⟩
    · exact Eq.mp (congrArg (fun t : N.toDGModule.carrier => t ∈ N.toDGModule.boundaries n)
        (hs a n x hx.1)) hb

end chainMap

section shear

/-- Two summands of a module, in two different degrees. -/
theorem isInternal_prod (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {m n : ℤ} (h : m ≠ n) :
    DirectSum.IsInternal fun i : ℤ => if i = m then LinearMap.range (LinearMap.inl k V W)
      else if i = n then LinearMap.range (LinearMap.inr k V W) else ⊥ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · refine Disjoint.mono_right (iSup₂_le (a := if i = m then LinearMap.range (LinearMap.inr k V W)
      else if i = n then LinearMap.range (LinearMap.inl k V W) else ⊤) fun j hj => ?_) ?_
    · split_ifs <;> simp_all
    · split_ifs <;> simp [LinearMap.disjoint_inl_inr, LinearMap.disjoint_inl_inr.symm]
  · refine eq_top_iff.2 (LinearMap.sup_range_inl_inr.ge.trans (sup_le ?_ ?_))
    · exact le_iSup_of_le m (by simp)
    · exact le_iSup_of_le n (by simp [h.symm])

variable (k) in
/-- The plane in degree `0` and the line in degree `-1`. -/
abbrev planeLine (n : ℤ) : Submodule k ((k × k) × k) :=
  if n = 0 then LinearMap.range (LinearMap.inl k (k × k) k)
    else if n = -1 then LinearMap.range (LinearMap.inr k (k × k) k) else ⊥

variable (k) in
/-- The map `((a, b), c) ↦ ((b, 0), 0)`. -/
abbrev upper : (k × k) × k →ₗ[k] (k × k) × k :=
  LinearMap.inl k (k × k) k ∘ₗ LinearMap.inl k k k ∘ₗ LinearMap.snd k k k ∘ₗ
    LinearMap.fst k (k × k) k

theorem upper_mem {n : ℤ} {v : (k × k) × k} (hv : v ∈ planeLine k n) :
    upper k v ∈ planeLine k n := by
  unfold planeLine at hv ⊢
  split_ifs at hv ⊢
  · exact ⟨_, rfl⟩
  · obtain ⟨c, rfl⟩ := hv
    exact zero_mem _
  · obtain rfl : v = 0 := hv
    rfl

variable (k) in
/-- The map `((a, b), c) ↦ ((0, 0), b)`. -/
abbrev toLine : (k × k) × k →ₗ[k] (k × k) × k :=
  LinearMap.inr k (k × k) k ∘ₗ LinearMap.snd k k k ∘ₗ LinearMap.fst k (k × k) k

theorem toLine_mem {n : ℤ} {v : (k × k) × k} (hv : v ∈ planeLine k n) :
    toLine k v ∈ planeLine k (n - 1) := by
  by_cases h0 : n = 0
  · subst h0
    exact ⟨_, rfl⟩
  · have h : toLine k v = 0 := by
      rw [planeLine, if_neg h0] at hv
      split_ifs at hv
      · obtain ⟨c, rfl⟩ := hv
        rfl
      · rw [(Submodule.mem_bot k).1 hv, map_zero]
    rw [h]
    exact zero_mem _

variable {x : H} (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x)

include hx in
/-- The counit of a primitive element is zero. -/
theorem counit_eq_zero : Coalgebra.counit (R := k) x = 0 := by
  have h := congrArg (Coalgebra.counit (R := k))
    (congrArg (TensorProduct.lid k H) (Coalgebra.rTensor_counit_comul (R := k) x))
  rw [hx] at h
  simpa using h

/-- The plane `k²` in degree `0` with the coaction of the matrix `(1 x; 0 1)`, for a primitive
element `x`, mapped onto its quotient by the invariant line, in degree `-1`. -/
noncomputable def shear : ComoduleComplex k H where
  toComod :=
    { carrier := (k × k) × k
      coact := (TensorProduct.mk k ((k × k) × k) H).flip 1 +
        (TensorProduct.mk k ((k × k) × k) H).flip x ∘ₗ upper k
      coassoc := by
        refine LinearMap.ext fun v => ?_
        have h0 : ((((0 : k), (0 : k)), (0 : k)) : (k × k) × k) = 0 := rfl
        simp [hx, TensorProduct.tmul_add, Algebra.TensorProduct.one_def, h0]
        abel
      counit := by
        refine LinearMap.ext fun v => ?_
        simp [counit_eq_zero hx] }
  deg := planeLine k
  isInternal := isInternal_prod (k × k) k (by decide)
  coact_mem {n v} hv :=
    ⟨(⟨v, hv⟩ : planeLine k n) ⊗ₜ[k] (1 : H) + (⟨_, upper_mem hv⟩ : planeLine k n) ⊗ₜ[k] x,
      map_add _ _ _⟩
  d := Comod.ofHom (toLine k) <| LinearMap.ext fun v => by
    change toLine k v ⊗ₜ[k] (1 : H) + (0 : (k × k) × k) ⊗ₜ[k] x =
      (toLine k).rTensor H (v ⊗ₜ[k] (1 : H) + upper k v ⊗ₜ[k] x)
    rw [map_add]
    rfl
  d_mem := toLine_mem
  d_d := Comod.hom_ext (LinearMap.ext fun _ => rfl)

/-- The inclusion of the invariant line into the plane. -/
noncomputable def invariantLine :
    ComoduleTuple.single (line (k := k) (1 : H) .one 0) ⟶ ComoduleTuple.single (shear hx) :=
  chainMap (Comod.ofHom (LinearMap.inl k (k × k) k ∘ₗ LinearMap.inl k k k) <|
      LinearMap.ext fun v : k => by
        change ((v, (0 : k)), (0 : k)) ⊗ₜ[k] (1 : H) + (0 : (k × k) × k) ⊗ₜ[k] x =
          ((v, (0 : k)), (0 : k)) ⊗ₜ[k] (1 : H)
        rw [TensorProduct.zero_tmul, add_zero])
    (fun n (v : k) hv => by
      change v ∈ (if n = 0 then (⊤ : Submodule k k) else ⊥) at hv
      change ((v, (0 : k)), (0 : k)) ∈ planeLine k n
      split_ifs at hv with h0
      · subst h0
        exact ⟨_, rfl⟩
      · obtain rfl : v = (0 : k) := hv
        exact zero_mem _)
    (Comod.hom_ext (LinearMap.ext fun _ : k => rfl))

/-- The inclusion of the invariant line is a quasi-isomorphism. -/
theorem invariantLine_mem_quasiIsoEdges :
    (⟨ComposableArrows.mk₁ (invariantLine hx), mk₁_mem_underlying _ rfl⟩ :
      (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∈
        ComoduleTuple.quasiIsoEdges := by
  refine (chainMap_mem_quasiIsoEdges_iff _ _ _).2 fun n => ⟨fun (y : (k × k) × k) hy => ?_,
    fun (v : k) hv hb => ?_⟩
  · have hy1 : y ∈ planeLine k n := hy.1
    have hc : y.1.2 = 0 := congrArg Prod.snd (show toLine k y = 0 from hy.2)
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨w, rfl⟩ := hy1
      have hw : w.1 ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥) := by simp
      refine ⟨w.1, ⟨hw, rfl⟩, 0, zero_mem _, (map_zero (toLine k)).trans (Eq.symm ?_)⟩
      change ((w.1, (0 : k)), (0 : k)) - LinearMap.inl k (k × k) k w = 0
      simp [Prod.ext_iff, show w.2 = 0 from hc]
    · rw [planeLine, if_neg h0] at hy1
      split_ifs at hy1 with h1
      · subst h1
        obtain ⟨c, rfl⟩ := hy1
        refine ⟨(0 : k), zero_mem _, ((0, -c), 0), ⟨(0, -c), rfl⟩, ?_⟩
        change LinearMap.inr k (k × k) k (-c) = 0 - LinearMap.inr k (k × k) k c
        rw [map_neg, zero_sub]
      · obtain rfl : y = 0 := hy1
        exact ⟨(0 : k), zero_mem _, 0, zero_mem _, (map_zero (toLine k)).trans (sub_self _).symm⟩
  · by_cases h0 : n = 0
    · subst h0
      obtain ⟨w, hw, e⟩ := hb
      obtain rfl : w = (0 : (k × k) × k) := hw
      have hv0 : (0 : (k × k) × k) = ((v, 0), 0) := (map_zero (toLine k)).symm.trans e
      obtain rfl : 0 = v := congrArg (fun t : (k × k) × k => t.1.1) hv0
      exact zero_mem _
    · have hv : v ∈ (if n = 0 then (⊤ : Submodule k k) else ⊥) := hv.1
      rw [if_neg h0] at hv
      obtain rfl : v = 0 := hv
      exact zero_mem _

/-- If `x` is not zero, no map back onto the invariant line is a quasi-isomorphism. -/
theorem notMem_quasiIsoEdges_of_shear (h0 : x ≠ 0)
    (g : ComoduleTuple.single (shear hx) ⟶ ComoduleTuple.single (line (1 : H) .one 0))
    (hg : g.1.indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{u})) :
    (⟨ComposableArrows.mk₁ g, mk₁_mem_underlying g hg⟩ :
      (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∉
        ComoduleTuple.quasiIsoEdges := by
  intro h
  have hS : fibre g.1.indexHom (0 : Fin 1) = {(0 : Fin 1)} := by
    rw [hg]
    exact ModuleTuple.fibre_id (n := (FinPtd.of 1 : FinPtd.{u})) 0
  let L := ComoduleComplex.component (M := fun _ : Fin 1 => shear hx) (N := line (1 : H) .one 0)
    (g.1.maps (0 : Fin 1)) hS 0
  let e₀ : (shear hx).deg 0 := ⟨((1, 0), 0), ⟨(1, 0), rfl⟩⟩
  let e₁ : (shear hx).deg 0 := ⟨((0, 1), 0), ⟨(0, 1), rfl⟩⟩
  have hL : (L e₀).1 = (0 : k) := by
    have hp : ((shear hx).piece 0).coact e₁ = e₁ ⊗ₜ[k] (1 : H) + e₀ ⊗ₜ[k] x := by
      refine (shear hx).injective_rTensor_subtype 0 ?_
      rw [ComoduleComplex.rTensor_subtype_piece_coact, map_add]
      rfl
    have hc : (L e₁).1 ⊗ₜ[k] (1 : H) = (L e₁).1 ⊗ₜ[k] (1 : H) + (L e₀).1 ⊗ₜ[k] x := by
      refine (ComoduleComplex.coact_component (M := fun _ : Fin 1 => shear hx)
        (N := line (1 : H) .one 0) (f := g.1.maps (0 : Fin 1)) hS (g.2 (0 : Fin 1)) 0 e₁).trans ?_
      rw [hp, map_add]
      rfl
    have hz := congrArg (TensorProduct.lid k H) (left_eq_add.1 hc)
    exact (smul_eq_zero.1 hz).resolve_right h0
  obtain ⟨w, hw, e⟩ := (h.2 (0 : Fin 1) (0 : Fin 1) (congrFun hg 0) 0).2 e₀.1 ⟨e₀.2, rfl⟩
    ⟨0, zero_mem _, (map_zero _).trans hL.symm⟩
  obtain rfl : w = (0 : (k × k) × k) := hw
  exact zero_ne_one (congrArg (fun t : (k × k) × k => t.1.1) ((map_zero (toLine k)).symm.trans e))

include hx in
/-- So over a bialgebra with a nonzero primitive element some quasi-isomorphism has no map back
that is a quasi-isomorphism. -/
theorem exists_mem_quasiIsoEdges_forall_notMem (h0 : x ≠ 0) :
    ∃ (M N : ComoduleComplex k H) (f : ComoduleTuple.single M ⟶ ComoduleTuple.single N)
      (hf : f.1.indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{u})),
      (⟨ComposableArrows.mk₁ f, mk₁_mem_underlying f hf⟩ :
        (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∈
          ComoduleTuple.quasiIsoEdges ∧
      ∀ (g : ComoduleTuple.single N ⟶ ComoduleTuple.single M)
        (hg : g.1.indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{u})),
        (⟨ComposableArrows.mk₁ g, mk₁_mem_underlying g hg⟩ :
          (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌) ∉
            ComoduleTuple.quasiIsoEdges :=
  ⟨_, _, invariantLine hx, rfl, invariantLine_mem_quasiIsoEdges hx,
    notMem_quasiIsoEdges_of_shear hx h0⟩

open AdditiveGroupHopf in
/-- So the trivial representation of the additive group is quasi-isomorphic to the complex of the
representation `(1 t; 0 1)` and its quotient, and there is no quasi-isomorphism back. -/
theorem additiveGroup_mem_quasiIsoEdges :
    (⟨ComposableArrows.mk₁ (invariantLine (ga_comul_X ℚ)), mk₁_mem_underlying _ rfl⟩ :
      (underlying (ComoduleTuple.proj ℚ (Polynomial ℚ)) : SSet.{1}) _⦋1⦌) ∈
        ComoduleTuple.quasiIsoEdges ∧
    ∀ (g : ComoduleTuple.single (shear (ga_comul_X ℚ)) ⟶
        ComoduleTuple.single (line (1 : Polynomial ℚ) .one 0))
      (hg : g.1.indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{0})),
      (⟨ComposableArrows.mk₁ g, mk₁_mem_underlying g hg⟩ :
        (underlying (ComoduleTuple.proj ℚ (Polynomial ℚ)) : SSet.{1}) _⦋1⦌) ∉
          ComoduleTuple.quasiIsoEdges :=
  ⟨invariantLine_mem_quasiIsoEdges _, notMem_quasiIsoEdges_of_shear _ Polynomial.X_ne_zero⟩

end shear

end DerivedGeometry.ComoduleTupleSanity
