import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Lifts
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Fibre

/-!
# The entries of a tuple of K-flat complexes

Over a scheme and the pointed set with `n` points the category of operators is the category of
`n`-tuples of K-flat complexes.  Taking the `j`-th entry is a natural strongly coCartesian morphism
over the identity of the scheme and the map `ρ^j`.

## Main definitions and results

* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.isUniversal_ofUnique`.
* `AlgebraicGeometry.Scheme.KFlatTuple.tupleFunctor`: tuples as objects over `n` points.
* `AlgebraicGeometry.Scheme.KFlatTuple.slot`, `isStronglyCocartesian_slot`: the entries.
* `AlgebraicGeometry.Scheme.KFlatTuple.slotTrans`: their naturality.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

namespace ComplexMultilinearMap

/-- The identity is universal among maps in one variable over the identity. -/
theorem isUniversal_ofUnique {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]
    (K : ι → CochainComplex X.Modules ℤ) : (ofUnique K).IsUniversal := by
  intro n G φ
  let z : ∀ U : X.Opens, ∀ a, GradedSection (K a) U := fun U a => ⟨n, 0⟩
  let H₀ : (K default).X n ⟶ G :=
    homOfSections (fun U => AddMonoidHom.mk'
        (fun v => φ.app U (Function.update (z U) default ⟨n, v⟩))
        fun v w => φ.map_add U _ default n v w)
      (fun {W V} h v => by
        refine Eq.trans (congrArg (φ.app V) (funext fun a => ?_)) (φ.naturality h _).symm
        obtain rfl := Unique.eq_default a
        rw [Function.update_self, Function.update_self]
        rfl)
      (fun W r v => (φ.map_smul W _ default n r v).trans
        (congrArg (fun c : Γ(X, W) => c •
            (show Γ(G, W) from φ.app W (Function.update (z W) default ⟨n, v⟩)))
          (ConcreteCategory.congr_hom (Scheme.Hom.id_app W) r)))
  have hx : ∀ (U : X.Opens) (x : ∀ a, GradedSection (K a) U),
      H₀.app U ((x default).component n) = φ.app U x := fun U x => by
    by_cases h : (x default).1 = n
    · subst h
      rw [GradedSection.component_self]
      refine congrArg (φ.app U) (funext fun a => ?_)
      obtain rfl := Unique.eq_default a
      exact Function.update_self _ _ _
    · rw [GradedSection.component_of_ne _ h, _root_.map_zero,
        φ.app_eq_zero U x (by rwa [Fintype.sum_unique])]
  refine ⟨H₀, hx, fun H hH => Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun v => ?_⟩
  have h := (hH U (Function.update (z U) default ⟨n, v⟩)).trans (hx U _).symm
  change H.app U (GradedSection.component _ n) = _ at h
  rw [Function.update_self, GradedSection.component_self ⟨n, v⟩] at h
  exact h

end ComplexMultilinearMap

namespace KFlatTuple

open ComplexMultilinearMap

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X : P.FullSubcategory} {n : ℕ}

variable (X n) in
/-- Tuples of K-flat complexes on a scheme as objects over `n` points. -/
def tupleFunctor :
    (Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) ⥤
      (proj.{u} (P := P)).Fiber ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) where
  obj K := ⟨⟨X, n, K⟩, rfl⟩
  map φ := ⟨ofHoms φ, isHomLift_ofHoms φ⟩
  map_id K := Subtype.ext (ofHoms_id (K := K))
  map_comp φ ψ := Subtype.ext (ofHoms_comp φ ψ)

instance faithful_tupleFunctor : (tupleFunctor X n).Faithful where
  map_injective h := ofHoms_injective (congrArg Subtype.val h)

instance full_tupleFunctor : (tupleFunctor X n).Full where
  map_surjective {K L} f := by
    obtain ⟨f, hf⟩ := f
    have e : (proj.{u} (P := P)).map f = 𝟙 _ :=
      (IsHomLift.fac' (proj.{u} (P := P)) (𝟙 ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})) f).trans
        ((Category.id_comp _).trans (Category.id_comp _))
    obtain ⟨φ, hφ⟩ := exists_ofHoms_eq f (congrArg (fun t : _ × _ => t.1.unop.hom) e)
      (congrArg Prod.snd e)
    exact ⟨φ, Subtype.ext hφ⟩

instance essSurj_tupleFunctor : (tupleFunctor X n).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨X', n', K⟩, h⟩ := a
    obtain rfl : X' = X := congrArg (fun t : _ × _ => t.1.unop) h
    obtain rfl : n' = n := congrArg (fun t : _ × FinPtd.{u + 1} => t.2.card) h
    exact ⟨K, ⟨Iso.refl _⟩⟩

instance isEquivalence_tupleFunctor : (tupleFunctor X n).IsEquivalence where

/-- The component in a degree of the value of a multilinear map in its natural degree. -/
theorem component_out {X Y : Scheme.{u}} {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}
    (φ : ComplexMultilinearMap f K L) (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (m : ℤ) :
    (φ.out U x).component m = φ.app U x m := by
  by_cases h : ∑ a, (x a).1 = m
  · rw [out_eq φ U x h]
    exact GradedSection.component_self _
  · exact (GradedSection.component_of_ne _ h).trans (φ.app_eq_zero U x m h).symm

/-- A composite of morphisms of tuples has no sign where a single point comes from the source. -/
theorem comp_map_app_of_subsingleton {A B C : KFlatTuple P} (f : A ⟶ B) (g : B ⟶ C)
    (k : Fin C.arity) [Subsingleton {i : Fin A.arity // (f.index i).bind g.index = some k}]
    (U : A.base.obj.left.Opens) (x : ∀ i, GradedSection (A.complex i).obj U) (m : ℤ) :
    ((f ≫ g).map k).app U (fun a => x a.1) m =
      (g.map k).app (f.base.left ⁻¹ᵁ U) (fun j => (f.map j.1).out U fun a => x a.1) m :=
  (congrArg₂ (fun t y => t • y)
    (congrArg Int.negOnePow (koszulExponent_eq_zero _ _ fun p q h _ =>
      h.ne (Subsingleton.elim q p))) rfl).trans
    ((congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans (one_smul _ _))

/-- The point sent to a point by `ρ^j` is `j`. -/
@[reducible] def uniqueRhoFiber (j : Fin n) (k : Fin 1) :
    Unique {a : Fin n // FinPtd.rho.{u + 1} n j a = some k} where
  default := ⟨j, (if_pos rfl).trans (congrArg some (Subsingleton.elim _ _))⟩
  uniq a := Subtype.ext (by_contra fun h => by simpa [FinPtd.rho, h] using a.2)

variable (K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory)

/-- The morphism from a tuple to its `j`-th entry. -/
def slot (j : Fin n) : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨X, 1, fun _ => K j⟩ where
  base := 𝟙 X.obj
  index := FinPtd.rho.{u + 1} n j
  map k :=
    letI := uniqueRhoFiber.{u} j k
    ComplexMultilinearMap.ofUnique
      fun a : {a : Fin n // FinPtd.rho.{u + 1} n j a = some k} => (K a.1).obj

/-- The morphism to an entry is strongly coCartesian over `ρ^j`. -/
theorem isStronglyCocartesian_slot (j : Fin n) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((𝟙 (op X), FinPtd.rho.{u + 1} n j) :
        ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1))
      (slot K j) :=
  isStronglyCocartesian_of_isUniversal (slot K j) fun k =>
    let : Unique {a : Fin n // FinPtd.rho.{u + 1} n j a = some k} := uniqueRhoFiber.{u} j k
    isUniversal_ofUnique fun a : {a : Fin n // FinPtd.rho.{u + 1} n j a = some k} => (K a.1).obj

variable {K L}

/-- The morphisms to the entries are natural. -/
theorem ofHoms_slot (φ : ∀ i, K i ⟶ L i) (j : Fin n) :
    ofHoms (P := P) φ ≫ slot L j = slot K j ≫ ofHoms fun _ => φ j := by
  have hs : ∀ (c : Fin n → Option (Fin 1)), c = FinPtd.rho.{u + 1} n j → ∀ k,
      Subsingleton {i : Fin n // c i = some k} := fun c hc k => by
    subst hc
    let := uniqueRhoFiber.{u} j k
    infer_instance
  have hl : (fun i => (some i).bind (slot (P := P) L j).index) = FinPtd.rho.{u + 1} n j := rfl
  have hr : (fun i => ((slot (P := P) K j).index i).bind some) = FinPtd.rho.{u + 1} n j :=
    funext fun i => Option.bind_fun_some _
  refine Hom.ext' rfl (hl.trans hr.symm) fun k U x m => heq_of_eq ?_
  refine (@comp_map_app_of_subsingleton _ _ _ _ _ (ofHoms φ) (slot L j) k (hs _ hl k) U x m).trans
    (Eq.trans ?_ (@comp_map_app_of_subsingleton _ _ _ _ _ (slot K j) (ofHoms fun _ => φ j) k
      (hs _ hr k) U x m).symm)
  let := uniqueRhoFiber.{u} j k
  let : Unique {i : Fin 1 // some i = some k} := uniqueFiber k
  let : Unique {i : Fin n // some i = some j} := uniqueFiber j
  change GradedSection.component ((ComplexMultilinearMap.ofHom
      (K := fun i : {i : Fin n // some i = some j} => (K i.1).obj) (φ j).hom).out U fun a => x a.1) m =
    ((φ j).hom.f m).app U (GradedSection.component ((ComplexMultilinearMap.ofUnique
      fun a : {a : Fin n // FinPtd.rho.{u + 1} n j a = some k} => (K a.1).obj).out U
        fun a => x a.1) m)
  rw [component_out, component_out]
  rfl

variable (X n) in
/-- The morphisms to the `j`-th entries, as a natural transformation. -/
def slotTrans (j : Fin n) :
    tupleFunctor X n ⋙ Functor.Fiber.fiberInclusion ⟶
      Pi.eval (fun _ : Fin n => (isKFlatQuasicoherent X.obj.left).FullSubcategory) j ⋙
        fibreFunctor X ⋙ Functor.Fiber.fiberInclusion where
  app K := slot K j
  naturality _ _ φ := ofHoms_slot φ j

theorem slotTrans_app (j : Fin n) (K : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (slotTrans X n j).app K = slot K j :=
  rfl

end KFlatTuple

end AlgebraicGeometry.Scheme
