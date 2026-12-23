import Canon.AlgebraicGeometry.Stack.Galois
import Canon.Lemmas.ComplementaryLemmas.Galois.FiniteField
import Canon.Lemmas.ComplementaryLemmas.Galois.StackShear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

universe w v u₁ u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Bicategory

/-- Along the identity `𝟙 X`, the group `Aut_X(X)` is trivial: every pair `(f, ψ : 𝟙 ≅ f ≫ 𝟙)` is
equivalent to `(𝟙, λ⁻¹)`.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
theorem AutOver.subsingleton_id {B : Type u₁} [Bicategory.{w, v} B] (X : B) :
    Subsingleton (AutOver (𝟙 X)) := by
  have key : ∀ e : EndOver (𝟙 X), (⟦e⟧ : EndOverClass (𝟙 X)) = ⟦EndOver.one⟧ := fun e =>
    _root_.Quotient.sound ⟨(ρ_ e.hom).symm ≪≫ e.iso.symm, by simp [EndOver.one]⟩
  have : Subsingleton (EndOverClass (𝟙 X)) := ⟨by
    rintro ⟨e⟩ ⟨e'⟩
    exact (key e).trans (key e').symm⟩
  exact ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

/-- In the locally discrete bicategory of types, every representative `(f, ψ)` of an element of
`Aut_Y(X)` has `f` a bijection: `Aut_Y(X)` consists of automorphisms, not all endomorphisms, over
`Y`.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
theorem AutOver.bijective_of_locallyDiscrete {X Y : LocallyDiscrete (Type u)} (q : X ⟶ Y)
    (g : AutOver q) (e : EndOver q) (he : ⟦e⟧ = (g : EndOverClass q)) :
    Function.Bijective e.hom.as := by
  obtain ⟨v, w, hvw, hwv⟩ := g
  rcases w with ⟨e'⟩
  dsimp only at he
  subst he
  obtain ⟨φ, -⟩ := _root_.Quotient.exact (s := EndOver.setoid q) (a := e.mul e')
    (b := EndOver.one) hvw
  obtain ⟨φ', -⟩ := _root_.Quotient.exact (s := EndOver.setoid q) (a := e'.mul e)
    (b := EndOver.one) hwv
  have h1 : e'.hom.as ≫ e.hom.as = 𝟙 X.as := congrArg Discrete.as (LocallyDiscrete.eq_of_hom φ.hom)
  have h2 : e.hom.as ≫ e'.hom.as = 𝟙 X.as :=
    congrArg Discrete.as (LocallyDiscrete.eq_of_hom φ'.hom)
  refine ⟨fun a b hab => ?_, fun y => ⟨e'.hom.as y, by simpa using ConcreteCategory.congr_hom h1 y⟩⟩
  have ha := ConcreteCategory.congr_hom h2 a
  have hb := ConcreteCategory.congr_hom h2 b
  simp at ha hb
  simpa [ha, hb] using congrArg (fun z => e'.hom.as z) hab

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

open scoped Pseudofunctor.StrongTrans

variable {S : Scheme.{u}} {X Y : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u'}}

/-- A Galois morphism `q : X → Y` over a connected `T`: the group `Aut_Y(X)` is simply transitive
on the objects of `X(T)` with a given image in `Y(T)`.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
theorem IsGalois.existsUnique_autOver {q : X ⟶ Y} (h : IsGalois q)
    (T : LocallyDiscrete (Over S)ᵒᵖ) [ConnectedSpace T.as.unop.left] (a b : X.obj T)
    (α : (q.app T).toFunctor.obj a ⟶ (q.app T).toFunctor.obj b) :
    ∃! g : AutOver q, ∃ i : (shearComponent q (g : EndOverClass q).out T).obj a ≅ ⟨a, b, α⟩,
      i.hom.left = 𝟙 a := by
  obtain ⟨_, _, _, _, _, d, hd⟩ := h.isEquivalence_shear
  have := hd T
  let F := (Comma.fst (q.app T).toFunctor (q.app T).toFunctor).prod' (d.translation T)
  have hconst : ∀ γ : C(T.as.unop.left, AutOver q), ∃ g, γ = .const _ g := fun γ => by
    obtain ⟨t⟩ := (inferInstance : Nonempty T.as.unop.left)
    refine ⟨γ t, ContinuousMap.ext fun s => ?_⟩
    exact (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
      ⟨s, trivial, rfl⟩ ⟨t, trivial, rfl⟩
  obtain ⟨g, hg⟩ := hconst ((d.translation T).obj ⟨a, b, α⟩).as
  refine ⟨g, ?_, ?_⟩
  · have e : (d.translation T).obj ((shearComponent q (g : EndOverClass q).out T).obj a) =
        (d.translation T).obj ⟨a, b, α⟩ :=
      Discrete.ext ((d.translation_shear g T a).trans hg.symm)
    let j : F.obj ((shearComponent q (g : EndOverClass q).out T).obj a) ≅ F.obj ⟨a, b, α⟩ :=
      Iso.prod (Iso.refl a) (eqToIso e)
    refine ⟨F.preimageIso j, ?_⟩
    have := congrArg _root_.Prod.fst (F.map_preimage j.hom)
    exact this
  · rintro g' ⟨i, -⟩
    have e := Discrete.eq_of_hom ((d.translation T).mapIso i).hom
    rw [d.translation_shear, hg] at e
    obtain ⟨t⟩ := (inferInstance : Nonempty T.as.unop.left)
    exact congrArg (fun γ : C(T.as.unop.left, AutOver q) => γ t) e

/-- The point stack over `Spec ℤ`: every fibre is the one-object discrete category. -/
noncomputable def pointStack : LocallyDiscrete (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ).obj
    (Cat.of (Discrete PUnit.{1}))).toPseudofunctor'

instance (T : LocallyDiscrete (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ) :
    IsGroupoid (pointStack.obj T) :=
  inferInstanceAs (IsGroupoid (Discrete PUnit.{1}))

instance (T : LocallyDiscrete (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ)
    (a b : pointStack.obj T) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton ((⟨PUnit.unit⟩ : Discrete PUnit.{1}) ⟶ ⟨PUnit.unit⟩))

/-- Any two objects of a fibre of the point stack are isomorphic. -/
noncomputable def pointIso {T : LocallyDiscrete (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ}
    (a b : pointStack.obj T) : a ≅ b :=
  eqToIso (Discrete.ext (α := PUnit.{1}) (Subsingleton.elim _ _))

/-- For a stack `X` with groupoid fibres, `X × Aut_X(X) → X ×_X X` is an equivalence: the group is
trivial and `X ×_X X` is `X`.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
theorem exists_translationFunction_id [∀ T, IsGroupoid (X.obj T)] :
    ∃ (_ : TopologicalSpace (AutOver (𝟙 X))) (_ : IsTopologicalGroup (AutOver (𝟙 X)))
      (_ : LocallyCompactSpace (AutOver (𝟙 X))) (_ : T2Space (AutOver (𝟙 X)))
      (_ : TotallyDisconnectedSpace (AutOver (𝟙 X))) (d : ComplementaryLemmas.TranslationFunction (𝟙 X)),
      ∀ T, ((Comma.fst _ _).prod' (d.translation T)).IsEquivalence := by
  have := AutOver.subsingleton_id X
  let _ : TopologicalSpace (AutOver (𝟙 X)) := ⊥
  have : DiscreteTopology (AutOver (𝟙 X)) := ⟨rfl⟩
  have hs : ∀ T : LocallyDiscrete (Over S)ᵒᵖ,
      Subsingleton C(T.as.unop.left, AutOver (𝟙 X)) := fun T =>
    ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  let d : ComplementaryLemmas.TranslationFunction (𝟙 X) :=
    { translation := fun T => (Functor.const _).obj ⟨.const _ 1⟩
      translation_restrict := fun _ _ => Subsingleton.elim _ _
      translation_shear := fun _ _ _ => Subsingleton.elim _ _ }
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, d,
    fun T => { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }⟩
  · intro A B m n h
    have hl : m.left = n.left := congrArg _root_.Prod.fst h
    have : IsIso A.hom := IsGroupoid.all_isIso (C := X.obj T) A.hom
    refine Comma.hom_ext _ _ hl ?_
    have h' : A.hom ≫ m.right = A.hom ≫ n.right :=
      m.w.symm.trans ((congrArg (fun z : A.left ⟶ B.left => z ≫ B.hom) hl).trans n.w)
    exact (cancel_epi A.hom).1 h'
  · intro A B m
    have : IsIso A.hom := IsGroupoid.all_isIso (C := X.obj T) A.hom
    refine ⟨⟨m.1, @inv (X.obj T) _ _ _ A.hom this ≫ m.1 ≫ B.hom, ?_⟩,
      Prod.ext rfl (Subsingleton.elim _ _)⟩
    exact (IsIso.hom_inv_id_assoc A.hom _).symm
  · rintro ⟨x, γ⟩
    obtain rfl : γ = ⟨.const _ 1⟩ := Discrete.ext (Subsingleton.elim _ _)
    exact ⟨⟨x, x, 𝟙 _⟩, ⟨Iso.refl _⟩⟩

/-- The identity of the point stack over `Spec ℤ` is Galois, with trivial group.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
theorem isGalois_id_pointStack : IsGalois (𝟙 pointStack) where
  faithfullyFlat U _ u := by
    refine ⟨Over.mk (𝟙 U), u, pointIso _ _, fun T n α => ⟨⟨⟨Over.homMk T.hom (by simp),
      pointIso _ _, Subsingleton.elim _ _⟩, fun ⟨h, β, hβ⟩ => ?_⟩⟩, ?_⟩
    · have hh : h = Over.homMk T.hom (by simp) := by
        apply Over.OverMorphism.ext
        simpa using Over.w h
      subst hh
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Iso.ext (Subsingleton.elim _ _))))
    · change FaithfullyFlat (𝟙 U.left)
      exact ⟨⟩
  isEquivalence_shear := exists_translationFunction_id

end CategoryTheory.Pseudofunctor.StrongTrans

namespace AlgebraicGeometry

open ComplementaryLemmas.Galois

/-- The spectrum of a finite field extension `L/K` is a Galois covering of that of `K` exactly when
`L/K` is a Galois extension.
Catalogue: ht-def-galois-covering-finite-tale-galois-morphism. -/
theorem isGaloisFiniteEtale_specMap_iff (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : IsGaloisFiniteEtale (specMap K L) ↔ IsGalois K L :=
  ⟨fun h => (isIso_shear_iff K L).1 h.isIso_shear, fun h =>
    ⟨isFinite_specMap K L, etale_specMap K L, (isIso_shear_iff K L).2 h⟩⟩

/-- The map from the stack of points of `Spec L` to that of `Spec K`, for a finite field extension
`L/K`, is Galois exactly when `L/K` is a Galois extension.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
theorem isGalois_pointsMap_specMap_iff (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Pseudofunctor.StrongTrans.IsGalois (pointsMap (Over.homMk (specMap K L) :
      Over.mk (specMap K L) ⟶ Over.mk (𝟙 (Spec (.of K))))) ↔ IsGalois K L :=
  isGalois_specOver_iff K L

/-- The map of stacks that belongs to the inclusion of the empty scheme is not Galois, since the
inclusion is not surjective.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
theorem not_isGalois_pointsMap_emptyTo {S : Scheme.{u}} [IsAffine S] [Nonempty S] :
    ¬ Pseudofunctor.StrongTrans.IsGalois (pointsMap (Over.homMk (Scheme.emptyTo S) :
      Over.mk (Scheme.emptyTo S) ⟶ Over.mk (𝟙 S))) := fun h => by
  obtain ⟨_, v, -, -, hV⟩ := h.faithfullyFlat (Over.mk (𝟙 S)) ‹_› (point (𝟙 _))
  obtain ⟨t, -⟩ := hV.toSurjective.surj (Nonempty.some ‹Nonempty S›)
  exact PEmpty.elim ((pointHom v).left t)

/-- If each automorphism of `A` goes down along `π : A ⟶ B` to exactly one automorphism of
`B`, then the automorphisms go down by a homomorphism. -/
theorem exists_restrictHom {C : Type*} [Category C] {A B : C} (π : A ⟶ B)
    (h : ∀ φ : Aut A, ∃! ψ : Aut B, φ.hom ≫ π = π ≫ ψ.hom) :
    ∃ r : Aut A →* Aut B, ∀ φ, φ.hom ≫ π = π ≫ (r φ).hom := by
  choose r hr hu using h
  refine ⟨MonoidHom.mk' r fun φ χ => (hu _ _ ?_).symm, hr⟩
  change (χ.hom ≫ φ.hom) ≫ π = π ≫ (r χ).hom ≫ (r φ).hom
  rw [Category.assoc, hr φ, ← Category.assoc, hr χ, Category.assoc]

/-- Let the field `Ω` be the union of an increasing sequence of finite Galois extensions `L n` of
`K`. Then `Spec Ω` is a pro-Galois covering of `Spec K`.
Catalogue: ht-def-pro-galois-covering. -/
theorem isProGalois_towerCone {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (L : ℕ →o IntermediateField K Ω) [∀ n, FiniteDimensional K (L n)]
    [∀ n, IsGalois K (L n)] (hL : ∀ x, ∃ n, x ∈ L n) : IsProGalois (tower L) (towerCone L) := by
  have hr : ∀ k, ∀ φ : Aut (towerCone L).pt, ∃! ψ : Aut ((tower L).obj k),
      φ.hom ≫ (towerCone L).π.app k = (towerCone L).π.app k ≫ ψ.hom := fun k φ => by
    obtain ⟨ψ, hψ, hu⟩ := existsUnique_restrict (K := K) (Ω := Ω) (E := L k.unop) φ
    exact ⟨ψ, Over.OverMorphism.ext hψ, fun χ hχ => hu χ (congrArg CommaMorphism.left hχ)⟩
  have ht : ∀ {k l : ℕᵒᵖ} (h : k ⟶ l) (φ : Aut ((tower L).obj k)),
      ∃! ψ : Aut ((tower L).obj l), φ.hom ≫ (tower L).map h = (tower L).map h ≫ ψ.hom :=
    fun {k l} h φ => by
      let _ : Algebra (L l.unop) (L k.unop) :=
        (IntermediateField.inclusion (L.monotone h.unop.le)).toRingHom.toAlgebra
      have : IsScalarTower K (L l.unop) (L k.unop) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      obtain ⟨ψ, hψ, hu⟩ := existsUnique_restrict (K := K) (Ω := L k.unop) (E := L l.unop) φ
      exact ⟨ψ, Over.OverMorphism.ext hψ, fun χ hχ => hu χ (congrArg CommaMorphism.left hχ)⟩
  choose r hr' using fun k => exists_restrictHom _ (hr k)
  choose t ht' using fun (k l : ℕᵒᵖ) (h : k ⟶ l) => exists_restrictHom _ (ht h)
  refine ⟨⟨isLimitTowerCone hL⟩, fun k => (isGaloisFiniteEtale_specMap_iff K (L k.unop)).2
    inferInstance, r, fun {k l} h => t k l h, hr', fun h ψ => ht' _ _ h ψ, fun {k l} h φ => ?_,
    fun ψ hψ => ?_⟩
  · refine (hr l φ).unique ?_ (hr' l φ)
    rw [← (towerCone L).w h, ← Category.assoc, hr' k φ, Category.assoc, ht' k l h, Category.assoc]
  · obtain ⟨φ, hφ, hu⟩ := existsUnique_extend (isLimitTowerCone hL) ψ fun {k l} h => by
      rw [ht' k l h, hψ h]
    exact ⟨φ, fun k => (hr k φ).unique (hr' k φ) (hφ k), fun χ hχ => hu χ fun k => by
      rw [hr' k χ, hχ k]⟩

/-- The spectrum of the algebraic closure of a finite field is a pro-Galois covering.
Catalogue: ht-def-pro-galois-covering. -/
theorem isProGalois_closureTower (K : Type u) [Field K] [Finite K] :
    IsProGalois (tower (closureTower K)) (towerCone (closureTower K)) :=
  isProGalois_towerCone _ (exists_mem_closureTower K)

/-- The field generated by a real cube root of `2` has finite degree. -/
theorem finiteDimensional_adjoin_cubeRoot {c : ℝ} (hc : c ^ 3 = 2) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
  IntermediateField.adjoin.finiteDimensional ⟨Polynomial.X ^ 3 - Polynomial.C 2,
    Polynomial.monic_X_pow_sub_C _ (by norm_num), by simp [hc]⟩

/-- The field `ℚ(∛2)` has degree three and no automorphisms besides the identity: its spectrum is
no Galois covering of that of `ℚ`.
Catalogue: ht-def-galois-covering-finite-tale-galois-morphism. -/
theorem not_isGaloisFiniteEtale_adjoin_cubeRoot {c : ℝ} (hc : c ^ 3 = 2) :
    ¬ IsGaloisFiniteEtale (specMap ℚ (IntermediateField.adjoin ℚ {c})) := by
  have := finiteDimensional_adjoin_cubeRoot hc
  rw [isGaloisFiniteEtale_specMap_iff]
  intro h
  let a : IntermediateField.adjoin ℚ {c} := ⟨c, IntermediateField.mem_adjoin_simple_self _ _⟩
  have ha : a ^ 3 = 2 := Subtype.ext hc
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) a).2 fun σ => by
    have h3 : (σ a) ^ 3 = a ^ 3 := by rw [← map_pow, ha, map_ofNat]
    exact Subtype.ext ((Odd.strictMono_pow (by decide : Odd 3)).injective
      (congrArg (algebraMap _ ℝ) h3))
  have hi : Irrational c := by
    refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hc) ?_ (by norm_num)
    rintro ⟨n, rfl⟩
    have h' : n ^ 3 = 2 := by exact_mod_cast hc
    have h1 : n < 2 := by nlinarith [sq_nonneg (n - 2), sq_nonneg n, sq_nonneg (n + 1)]
    have h2 : 1 < n := by nlinarith [sq_nonneg (n - 1), sq_nonneg n, sq_nonneg (n + 1)]
    omega
  exact hi ⟨q, congrArg Subtype.val hq⟩

/-- A map from a connected scheme to a disjoint union goes into one of the pieces. -/
theorem exists_comp_sigmaι {σ : Type u} (g : σ → Scheme.{u}) {T : Scheme.{u}} [ConnectedSpace T]
    (f : T ⟶ ∐ g) : ∃ (i : σ) (h : T ⟶ g i), h ≫ Sigma.ι g i = f := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  obtain ⟨i, y, hy⟩ := (sigmaOpenCover g).exists_eq (f t)
  have hr : IsClopen (Set.range (Sigma.ι g i)) := by
    refine ⟨⟨?_⟩, (Sigma.ι g i).isOpenEmbedding.isOpen_range⟩
    have : (Set.range (Sigma.ι g i))ᶜ = ⋃ j : {j // j ≠ i}, Set.range (Sigma.ι g j.1) := by
      ext x
      obtain ⟨j, z, hz⟩ := (sigmaOpenCover g).exists_eq x
      have hz' : Sigma.ι g j z = x := hz
      subst hz'
      simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_iUnion, not_exists]
      refine ⟨fun h => ⟨⟨j, ?_⟩, z, rfl⟩, ?_⟩
      · rintro rfl
        exact h z rfl
      · rintro ⟨⟨k, hk⟩, w, hw⟩ w' hw'
        have := (sigmaι_eq_iff g k i w w').1 (hw.trans hw'.symm)
        exact hk (congrArg Sigma.fst this)
    rw [this]
    exact isOpen_iUnion fun j => (Sigma.ι g j.1).isOpenEmbedding.isOpen_range
  have hsub : Set.range f ⊆ Set.range (Sigma.ι g i) := by
    refine (isPreconnected_range f.continuous).subset_isClopen hr ⟨f t, ⟨t, rfl⟩, ⟨y, hy⟩⟩
  exact ⟨i, IsOpenImmersion.lift (Sigma.ι g i) f hsub, IsOpenImmersion.lift_fac _ _ hsub⟩

/-- The automorphisms of a Galois covering are simply transitive on the maps from a connected
scheme `T` to `X` with a given composite to `S`.
Catalogue: ht-def-galois-covering-finite-tale-galois-morphism. -/
theorem IsGaloisFiniteEtale.existsUnique_aut {X S T : Scheme.{u}} [ConnectedSpace T] {p : X ⟶ S}
    (h : IsGaloisFiniteEtale p) (x y : T ⟶ X) (hxy : x ≫ p = y ≫ p) :
    ∃! φ : Aut (Over.mk p), x ≫ φ.hom.left = y := by
  have := h.isIso_shear
  have hs (φ : Aut (Over.mk p)) (z : T ⟶ X) :
      (z ≫ Sigma.ι (fun _ : Aut (Over.mk p) => X) φ) ≫ ComplementaryLemmas.autShear p =
        pullback.lift x y hxy ↔
        z = x ∧ z ≫ φ.hom.left = y := by
    have e : Sigma.ι (fun _ : Aut (Over.mk p) => X) φ ≫ ComplementaryLemmas.autShear p =
        pullback.lift (𝟙 X) φ.hom.left (by simpa using (Over.w φ.hom).symm) := Sigma.ι_desc _ _
    rw [Category.assoc, e, pullback.hom_ext_iff, Category.assoc, Category.assoc, pullback.lift_fst,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
  obtain ⟨φ, z, hz⟩ := exists_comp_sigmaι _ (pullback.lift x y hxy ≫ inv (ComplementaryLemmas.autShear p))
  have hφ := (hs φ z).1 ((IsIso.eq_comp_inv _).1 hz)
  refine ⟨φ, hφ.1 ▸ hφ.2, fun χ hχ => ?_⟩
  have hχ' := (IsIso.eq_comp_inv _).2 ((hs χ x).2 ⟨rfl, hχ⟩)
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  have e : Sigma.ι (fun _ : Aut (Over.mk p) => X) χ (x t) = Sigma.ι (fun _ => X) φ (z t) :=
    congrArg (fun f : T ⟶ _ => f t) (hχ'.trans hz.symm)
  exact congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).1 e)

/-- A cone with empty apex over the constant tower at `S` (for `S` nonempty) is not pro-Galois:
it is not a limit.
Catalogue: ht-def-pro-galois-covering. -/
theorem not_isProGalois_of_isEmpty {S : Scheme.{u}} [Nonempty S]
    (c : Cone ((Functor.const ℕᵒᵖ).obj (Over.mk (𝟙 S)))) [IsEmpty c.pt.left] :
    ¬ IsProGalois ((Functor.const ℕᵒᵖ).obj (Over.mk (𝟙 S))) c := by
  intro h
  obtain ⟨hc⟩ := h.isLimit
  obtain ⟨s⟩ := ‹Nonempty S›
  exact IsEmpty.false ((hc.lift (constCone ℕᵒᵖ (Over.mk (𝟙 S)))).left s)

end AlgebraicGeometry
