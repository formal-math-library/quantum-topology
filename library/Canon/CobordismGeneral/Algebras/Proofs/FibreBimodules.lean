import Canon.CobordismGeneral.Algebras.Proofs.EdgeCategory
import Canon.CobordismGeneral.Algebras.Proofs.EndsFibre
import Canon.CobordismGeneral.Algebras.Proofs.FamilySegalMap
import Canon.CobordismGeneral.Algebras.Proofs.Objects

/-!
# The arrows between two algebras are their bimodules

The category of families of one step over `⟨1⟩` with two given ends, the algebras of these ends
being identified with `A` and `B`, is equivalent to the category of `(A, B)`-bimodules of countable
dimension.  Degenerate strings go to regular bimodules and the long side of a string of two steps
to the relative tensor product of the two short ones.

## Main definitions and results

* `CobordismGeneral.Algebras.fibreBimodules`: the functor, and
  `isEquivalence_fibreBimodules`.
* `CobordismGeneral.Algebras.fibreBimodulesConstIso`: identities.
* `CobordismGeneral.Algebras.nonempty_fibreBimodules_comp_iso`: composites.
-/

open CategoryTheory Simplicial Opposite Morita MulOpposite HigherCat
open scoped Cardinal

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

/-- The strings of one step over `⟨1⟩` with two given vertices. -/
abbrev FamilyFibre (a b : Family k 1 0) :=
  EndsFibre (Family.pull (m := 1) (m' := 1) (vertexMap (p := 1) 0) id rfl)
    (Family.pull (vertexMap 1) id rfl) a b

/-- Equalities of families act trivially on the algebras of their vertices. -/
theorem app_eqToHom_trans {p : ℕ} {F G H : Family k 1 p} (e : F = G) (e' : G = H) (i : Fin (p + 1))
    (x : (F.chain (Labels.single 0)).car i i le_rfl) :
    Chain.Hom.app (Family.Hom.app (eqToHom e') (Labels.single 0)) le_rfl
        (Chain.Hom.app (Family.Hom.app (eqToHom e) (Labels.single 0)) le_rfl x) =
      Chain.Hom.app (Family.Hom.app (eqToHom (e.trans e')) (Labels.single 0)) le_rfl x := by
  subst e e'
  rfl

section Functor

variable {A B : Alg2 k} {a b : Family k 1 0} (eA : A.carrier ≃ₐ[k] a.objAlg.carrier)
  (eB : B.carrier ≃ₐ[k] b.objAlg.carrier)

/-- An isomorphism with the algebra of an object, moved along an equality of objects. -/
def moveMark (eA : A.carrier ≃ₐ[k] a.objAlg.carrier) {a' : Family k 1 0} (h : a' = a) :
    A.carrier ≃ₐ[k] a'.objAlg.carrier :=
  eA.trans (Chain.Hom.vertexEquiv
    ((Family.evalAt k (Labels.single 0)).map (eqToHom h.symm)) 0)

/-- Moving marks along equalities keeps their vectors. -/
theorem moveMark_coe {a' : Family k 1 0} (h : a' = a) (t : A.carrier) :
    (show (a'.chain (Labels.single 0)).car 0 0 le_rfl from moveMark eA h t : CountableSpace k) =
      (show (a.chain (Labels.single 0)).car 0 0 le_rfl from eA t : CountableSpace k) := by
  subst h
  rfl

/-- The marked chain of a string with given ends. -/
def fibreMarked : FamilyFibre a b ⥤ MarkedEdge A B where
  obj x :=
    { chain := (Family.evalAt k (Labels.single 0)).obj x.obj
      left := moveMark eA x.fst
      right := moveMark eB x.snd }
  map {x y} f := ⟨(Family.evalAt k (Labels.single 0)).map f.1,
    fun t => (congrArg (fun g => Chain.Hom.app (Family.Hom.app g (Labels.single 0)) le_rfl
        (moveMark eA x.fst t)) f.2.1).trans
      (app_eqToHom_trans x.fst.symm (x.fst.trans y.fst.symm) 0 (eA t)),
    fun t => (congrArg (fun g => Chain.Hom.app (Family.Hom.app g (Labels.single 0)) le_rfl
        (moveMark eB x.snd t)) f.2.2).trans
      (app_eqToHom_trans x.snd.symm (x.snd.trans y.snd.symm) 0 (eB t))⟩

instance : (fibreMarked eA eB).Faithful where
  map_injective h := EndsFibre.hom_ext
    ((Family.evalAt k (Labels.single (0 : Fin 1))).map_injective (congrArg Subtype.val h))

instance : (fibreMarked eA eB).Full where
  map_surjective {x y} g := by
    obtain ⟨f, hf⟩ := (Family.evalAt k (Labels.single (0 : Fin 1))).map_surjective g.1
    refine ⟨⟨f, ?_, ?_⟩, Subtype.ext hf⟩
    · refine (Family.evalAt k (Labels.single (0 : Fin 1))).map_injective
        (point_hom_ext fun u => ?_)
      obtain ⟨t, rfl⟩ := ((fibreMarked eA eB).obj x).left.surjective u
      refine (congrArg (fun φ => Chain.Hom.app φ (le_refl (0 : Fin 2))
        (((fibreMarked eA eB).obj x).left t)) hf).trans ((g.2.1 t).trans ?_)
      exact (app_eqToHom_trans x.fst.symm (x.fst.trans y.fst.symm) 0 (eA t)).symm
    · refine (Family.evalAt k (Labels.single (0 : Fin 1))).map_injective
        (point_hom_ext fun u => ?_)
      obtain ⟨t, rfl⟩ := ((fibreMarked eA eB).obj x).right.surjective u
      refine (congrArg (fun φ => Chain.Hom.app φ (le_refl (1 : Fin 2))
        (((fibreMarked eA eB).obj x).right t)) hf).trans ((g.2.2 t).trans ?_)
      exact (app_eqToHom_trans x.snd.symm (x.snd.trans y.snd.symm) 0 (eB t)).symm

/-- Every marked chain is that of a string with the given ends, as soon as every chain of one
step extends to a string. -/
theorem essSurj_fibreMarked
    (h : ∀ C : Chain k 1, ∃ F : Family k 1 1, Nonempty (F.chain (Labels.single 0) ≅ C)) :
    (fibreMarked eA eB).EssSurj := by
  refine ⟨fun Y => ?_⟩
  obtain ⟨F, ⟨φ⟩⟩ := h Y.chain
  have hF : ∀ i : Fin 2, Function.Bijective (Chain.Hom.app φ.hom (le_refl i)) :=
    fun i => φ.hom.bijective i
  let ends : Fin 2 → Family k 1 0 := Fin.cases a fun _ => b
  let E := Family.evalAt k (m := 1) (p := 0) (Labels.single 0)
  let β : ∀ i, (Family.pull (vertexMap i) id rfl).obj F ≅ ends i :=
    Fin.cases
      (E.preimageIso (pointIso ((Chain.Hom.vertexEquiv φ.hom 0).trans (Y.left.symm.trans eA))))
      fun i => by
        obtain rfl := Fin.fin_one_eq_zero i
        exact E.preimageIso
          (pointIso ((Chain.Hom.vertexEquiv φ.hom 1).trans (Y.right.symm.trans eB)))
  obtain ⟨G, ψ, hG, hψ⟩ := Family.exists_lift F ends β
  let x : FamilyFibre a b := ⟨G, hG 0, hG 1⟩
  let e : G.chain (Labels.single 0) ≅ Y.chain :=
    ((Family.evalAt k (Labels.single 0)).mapIso ψ).symm ≪≫ φ
  have key : ∀ (u : (F.chain (Labels.single 0)).car 0 0 le_rfl),
      Chain.Hom.app (Family.Hom.app ψ.hom (Labels.single 0)) le_rfl u =
        moveMark eA x.fst (Y.left.symm (Chain.Hom.app φ.hom le_rfl u)) := fun u => by
    refine (congrArg (fun g => Chain.Hom.app (Family.Hom.app g (Labels.single 0))
      (le_refl (0 : Fin 1)) u) (hψ 0)).trans ?_
    exact congrArg (fun g : E.obj ((Family.pull (vertexMap (0 : Fin 2)) id rfl).obj F) ⟶
        E.obj (ends 0) =>
      Chain.Hom.app (Family.Hom.app (eqToHom (hG 0).symm) (Labels.single 0)) le_rfl
        (Chain.Hom.app g (le_refl (0 : Fin 1)) u)) (E.map_preimage _)
  have key' : ∀ (u : (F.chain (Labels.single 0)).car 1 1 le_rfl),
      Chain.Hom.app (Family.Hom.app ψ.hom (Labels.single 0)) le_rfl u =
        moveMark eB x.snd (Y.right.symm (Chain.Hom.app φ.hom le_rfl u)) := fun u => by
    refine (congrArg (fun g => Chain.Hom.app (Family.Hom.app g (Labels.single 0))
      (le_refl (0 : Fin 1)) u) (hψ 1)).trans ?_
    exact congrArg (fun g : E.obj ((Family.pull (vertexMap (1 : Fin 2)) id rfl).obj F) ⟶
        E.obj (ends 1) =>
      Chain.Hom.app (Family.Hom.app (eqToHom (hG 1).symm) (Labels.single 0)) le_rfl
        (Chain.Hom.app g (le_refl (0 : Fin 1)) u)) (E.map_preimage _)
  have cancel : ∀ (i : Fin 2) (u : (F.chain (Labels.single 0)).car i i le_rfl),
      Chain.Hom.app e.hom le_rfl (Chain.Hom.app (Family.Hom.app ψ.hom (Labels.single 0)) le_rfl u) =
        Chain.Hom.app φ.hom le_rfl u := fun i u => congrArg (fun z => Chain.Hom.app φ.hom le_rfl z)
    (congrArg (fun g => Chain.Hom.app (Family.Hom.app g (Labels.single 0)) (le_refl i) u)
      ψ.hom_inv_id)
  refine ⟨x, ⟨MarkedEdge.isoMk e (fun t => by
      obtain ⟨u, hu⟩ := (hF 0).2 (Y.left t)
      have := key u
      rw [hu, AlgEquiv.symm_apply_apply] at this
      exact (congrArg _ this.symm).trans ((cancel 0 u).trans hu)) (fun t => by
      obtain ⟨u, hu⟩ := (hF 1).2 (Y.right t)
      have := key' u
      rw [hu, AlgEquiv.symm_apply_apply] at this
      exact (congrArg _ this.symm).trans ((cancel 1 u).trans hu))⟩⟩

/-- The bimodule of a string with given ends. -/
def fibreBimodules : FamilyFibre a b ⥤ (countableBimodules A B).FullSubcategory :=
  fibreMarked eA eB ⋙ MarkedEdge.bimoduleFunctor A B

/-- The strings with given ends are equivalent to the bimodules of countable dimension. -/
theorem isEquivalence_fibreBimodules (hA : Module.rank k A.carrier ≤ ℵ₀)
    (hB : Module.rank k B.carrier ≤ ℵ₀)
    (h : ∀ C : Chain k 1, ∃ F : Family k 1 1, Nonempty (F.chain (Labels.single 0) ≅ C)) :
    (fibreBimodules eA eB).IsEquivalence :=
  have := essSurj_fibreMarked eA eB h
  have := MarkedEdge.isEquivalence_bimoduleFunctor hA hB
  have : (fibreMarked eA eB).IsEquivalence := { }
  inferInstanceAs (fibreMarked eA eB ⋙ MarkedEdge.bimoduleFunctor A B).IsEquivalence

end Functor

section Identity

variable {A : Alg2 k} {a : Family k 1 0} (eA : A.carrier ≃ₐ[k] a.objAlg.carrier)

/-- The degenerate string at an object, with its two ends. -/
abbrev degenerateString (a : Family k 1 0) : FamilyFibre a a :=
  ⟨(Family.pull (OrderHom.const (Fin 2) (0 : Fin 1)) id rfl).obj a,
    congrArg (fun θ : Fin 1 →o Fin 1 => (Family.pull θ id rfl).obj a)
      (OrderHom.ext ((OrderHom.const (Fin 2) (0 : Fin 1)).comp (vertexMap 0)) OrderHom.id
        (Subsingleton.elim _ _)),
    congrArg (fun θ : Fin 1 →o Fin 1 => (Family.pull θ id rfl).obj a)
      (OrderHom.ext ((OrderHom.const (Fin 2) (0 : Fin 1)).comp (vertexMap 1)) OrderHom.id
        (Subsingleton.elim _ _))⟩

/-- A degenerate string gives the regular bimodule, whatever the proofs of its ends. -/
def fibreBimodulesConstIso (x : FamilyFibre a a) (hx : x.obj = (degenerateString a).obj) :
    ((fibreBimodules eA eA).obj x).obj ≅ 𝟙 A := by
  obtain ⟨o, h₀, h₁⟩ := x
  obtain rfl := hx
  let S : Labels 1 := Labels.single 0
  let e : (a.chain S).car 0 0 le_rfl ≃ₗ[k] A.carrier :=
    { toFun := fun m => eA.symm m
      map_add' := fun m m' => map_add eA.symm m m'
      map_smul' := fun r m => map_smul eA.symm r m
      invFun := fun t => eA t
      left_inv := fun m => eA.apply_symm_apply m
      right_inv := fun t => eA.symm_apply_apply t }
  refine BimoduleCat.isoMk (N := 𝟙 A) e ⟨fun t (m : (a.chain S).car 0 0 le_rfl) => ?_,
    fun t (m : (a.chain S).car 0 0 le_rfl) => ?_⟩
  · refine (congrArg (fun z : (a.chain S).car 0 0 le_rfl => e ((a.chain S).comp le_rfl le_rfl z m))
      (Subtype.ext (moveMark_coe eA h₀ t))).trans ?_
    exact (eA.symm.map_mul' (eA t) m).trans (congrArg (· * e m) (eA.symm_apply_apply t))
  · refine (congrArg (fun z : (a.chain S).car 0 0 le_rfl => e ((a.chain S).comp le_rfl le_rfl m z))
      (Subtype.ext (moveMark_coe eA h₁ t.unop))).trans ?_
    exact (eA.symm.map_mul' m (eA t.unop)).trans
      (congrArg (e m * ·) (eA.symm_apply_apply t.unop))

end Identity

section Composite

variable {A B D : Alg2 k} {a b c : Family k 1 0} (eA : A.carrier ≃ₐ[k] a.objAlg.carrier)
  (eB : B.carrier ≃ₐ[k] b.objAlg.carrier) (eD : D.carrier ≃ₐ[k] c.objAlg.carrier)

/-- For a string of two steps with given vertices, the bimodule of the long side is the relative
tensor product of those of the two short sides. -/
theorem nonempty_fibreBimodules_comp_iso (τ : Family k 1 2) (f : FamilyFibre a b)
    (g : FamilyFibre b c) (w : FamilyFibre a c)
    (hf : f.obj = (Family.pull (SimplexCategory.δ (2 : Fin 3)).toOrderHom id rfl).obj τ)
    (hg : g.obj = (Family.pull (SimplexCategory.δ (0 : Fin 3)).toOrderHom id rfl).obj τ)
    (hw : w.obj = (Family.pull (SimplexCategory.δ (1 : Fin 3)).toOrderHom id rfl).obj τ) :
    Nonempty (((fibreBimodules eA eD).obj w).obj ≅
      ((fibreBimodules eA eB).obj f).obj ≫ ((fibreBimodules eB eD).obj g).obj) := by
  obtain ⟨f, f₀, f₁⟩ := f
  obtain ⟨g, g₀, g₁⟩ := g
  obtain ⟨w, w₀, w₁⟩ := w
  obtain rfl := hf
  obtain rfl := hg
  obtain rfl := hw
  exact ⟨markedCompIso (τ.chain (Labels.single 0)) (i := (0 : Fin 3)) (j := 1) (l := 2)
    (by decide) (by decide) (moveMark eA f₀) (moveMark eB f₁) (moveMark eD g₁)⟩

end Composite

end CobordismGeneral.Algebras
