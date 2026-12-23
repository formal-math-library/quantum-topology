import Canon.ClassicalLanglands.DModule.FormOperators
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf

/-!
# Top forms form a sheaf

Top forms agree if they agree near every point, and compatible forms on the members of a cover
glue uniquely; so do compatible operators on forms.

## Main results

* `ClassicalLanglands.TopForm.ext_nhds`, `ClassicalLanglands.TopForm.exists_gluing`.
* `ClassicalLanglands.exists_gluing_formOperators`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

lemma restrictVectorField_add {U U' : X.left.Opens} (h : U' ≤ U) (θ θ' : vectorFields X U) :
    restrictVectorField h (θ + θ') = restrictVectorField h θ + restrictVectorField h θ' :=
  rfl

lemma restrictVectorField_smul {U U' : X.left.Opens} (h : U' ≤ U) (a : Γ(X.left, U))
    (θ : vectorFields X U) :
    restrictVectorField h (a • θ) = restrictSections X h a • restrictVectorField h θ :=
  Subtype.ext (Subtype.ext (funext fun V => congrArg (Algebra.lsmul k k Γ(X.left, V.1) · * _)
    (restrictSections_restrictSections X h V.2 a).symm))

lemma TopForm.restrict_restrict {U U' U'' : X.left.Opens} (h : U' ≤ U) (h' : U'' ≤ U')
    (η : TopForm X U) :
    TopForm.restrict h' (TopForm.restrict h η) = TopForm.restrict (h'.trans h) η :=
  rfl

/-- Forms agree if they agree near every point. -/
theorem TopForm.ext_nhds {U : X.left.Opens} {η ζ : TopForm X U}
    (h : ∀ x ∈ U, ∃ (T : X.left.Opens) (hT : T ≤ U),
      x ∈ T ∧ TopForm.restrict hT η = TopForm.restrict hT ζ) : η = ζ := by
  ext m W v
  refine sections_ext_nhds X fun x hx => ?_
  obtain ⟨T, hT, hxT, he⟩ := h x (W.2 hx).1
  refine ⟨W.1 ⊓ T, inf_le_left, ⟨hx, hxT⟩, ?_⟩
  have hW' : W.1 ⊓ T ≤ T ⊓ dimensionLocus X m :=
    le_inf inf_le_right ((inf_le_left.trans W.2).trans inf_le_right)
  have key := fun ξ : TopForm X U =>
    ξ.restrict_eval (W' := ⟨W.1 ⊓ T, inf_le_left.trans W.2⟩) (inf_le_left : W.1 ⊓ T ≤ W.1) v
  refine (key η).trans (Eq.trans ?_ (key ζ).symm)
  exact congrArg (fun ξ : TopForm X T => ξ.eval m ⟨W.1 ⊓ T, hW'⟩
    fun j => restrictVectorField inf_le_left (v j)) he

/-- A function which becomes alternating and linear under a change of scalars satisfies the laws of
alternating forms after the change of scalars. -/
lemma alternating_of_piece {A B M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [CommRing B] [AddCommGroup N] [Module B N] {m : ℕ} (r : A →+* B) (g : M →+ N)
    (hg : ∀ (a : A) x, g (a • x) = r a • g x) (ω : N [⋀^Fin m]→ₗ[B] B)
    (F : (Fin m → M) → A) (hF : ∀ v, r (F v) = ω fun l => g (v l)) :
    (∀ [DecidableEq (Fin m)] (v : Fin m → M) j x y, r (F (Function.update v j (x + y))) =
        r (F (Function.update v j x) + F (Function.update v j y))) ∧
      (∀ [DecidableEq (Fin m)] (v : Fin m → M) j (a : A) x, r (F (Function.update v j (a • x))) =
        r (a • F (Function.update v j x))) ∧
      ∀ (v : Fin m → M) i j, v i = v j → i ≠ j → r (F v) = r 0 := by
  refine ⟨fun v j x y => ?_, fun v j a x => ?_, fun v a b hab hne => ?_⟩
  · rw [map_add, hF, hF, hF]
    have e : ∀ z, (fun l => g (Function.update v j z l)) =
        Function.update (fun l => g (v l)) j (g z) :=
      fun z => funext fun l => Function.apply_update (fun _ => g) v j z l
    simp only [e, map_add, AlternatingMap.map_update_add]
  · rw [smul_eq_mul, map_mul, hF, hF]
    have e : ∀ z, (fun l => g (Function.update v j z l)) =
        Function.update (fun l => g (v l)) j (g z) :=
      fun z => funext fun l => Function.apply_update (fun _ => g) v j z l
    simp only [e, hg, AlternatingMap.map_update_smul, smul_eq_mul]
  · rw [map_zero, hF]
    exact ω.map_eq_zero_of_eq _ (congrArg g hab) hne

/-- On a presheaf of modules whose sections over the opens inside `U` are given by those over a
cover `T` of `U`, compatible operators on the members of the cover glue. -/
theorem exists_gluing_end {k L ι : Type*} [CommRing k] [PartialOrder L] [Min L]
    (left : ∀ {V W : L}, V ⊓ W ≤ V) (right : ∀ {V W : L}, V ⊓ W ≤ W)
    (mono : ∀ {V W Z : L}, V ≤ W → V ⊓ Z ≤ W ⊓ Z) {M : L → Type*}
    [∀ V, AddCommGroup (M V)] [∀ V, Module k (M V)] {T : ι → L} {U : L}
    (res : ∀ {V W : L}, W ≤ V → M V →+ M W)
    (hsmul : ∀ {V W : L} (h : W ≤ V) (r : k) (x : M V), res h (r • x) = r • res h x)
    (hres : ∀ {V W Z : L} (h : W ≤ V) (h' : Z ≤ W) (x : M V), res h' (res h x) = res (h'.trans h) x)
    (hT : ∀ i, T i ≤ U)
    (hsep : ∀ V ≤ U, ∀ x y : M V,
      (∀ i, res (left : V ⊓ T i ≤ V) x = res left y) → x = y)
    (covers : L → (ι → L) → Prop) (hcovers : ∀ V ≤ U, covers V fun i => V ⊓ T i)
    (hglue : ∀ V (S : ι → L) (hS : ∀ i, S i ≤ V), covers V S → ∀ x : ∀ i, M (S i),
      (∀ i j, res (left : S i ⊓ S j ≤ S i) (x i) = res right (x j)) → ∃ y, ∀ i, res (hS i) y = x i)
    (ψ : ∀ i, ∀ V : {V // V ≤ T i}, Module.End k (M V.1))
    (hψ : ∀ i (V V' : {V // V ≤ T i}) (h : V'.1 ≤ V.1) x, res h (ψ i V x) = ψ i V' (res h x))
    (compat : ∀ i j V (hi : V ≤ T i) (hj : V ≤ T j), ψ i ⟨V, hi⟩ = ψ j ⟨V, hj⟩) :
    ∃ φ : ∀ V : {V // V ≤ U}, Module.End k (M V.1),
      (∀ (V V' : {V // V ≤ U}) (h : V'.1 ≤ V.1) x, res h (φ V x) = φ V' (res h x)) ∧
        ∀ i (V : {V // V ≤ T i}), φ ⟨V.1, V.2.trans (hT i)⟩ = ψ i V := by
  have key (V : {V // V ≤ U}) (x : M V.1) : ∃ y : M V.1, ∀ i,
      res left y = ψ i ⟨V.1 ⊓ T i, right⟩ (res left x) := by
    refine hglue V.1 _ (fun _ => left) (hcovers V.1 V.2) _ fun i j => ?_
    have hi : V.1 ⊓ T i ⊓ (V.1 ⊓ T j) ≤ T i := left.trans right
    have hj : V.1 ⊓ T i ⊓ (V.1 ⊓ T j) ≤ T j := right.trans right
    rw [hψ i ⟨_, right⟩ ⟨_, hi⟩ left, hψ j ⟨_, right⟩ ⟨_, hj⟩ right,
      compat i j _ hi hj, hres, hres]
  choose F hF using key
  refine ⟨fun V =>
    { toFun := F V
      map_add' := fun x y => hsep _ V.2 _ _ fun i => by simp only [map_add, hF]
      map_smul' := fun r x => hsep _ V.2 _ _ fun i => by
        simp only [hsmul, map_smul, hF, RingHom.id_apply] },
    fun V V' h x => hsep _ V'.2 _ _ fun i => ?_,
    fun i V => LinearMap.ext fun x => hsep _ (V.2.trans (hT i)) _ _ fun j => ?_⟩
  · refine Eq.trans ?_ (hF V' _ i).symm
    have e := congrArg (res (mono h : V'.1 ⊓ T i ≤ V.1 ⊓ T i)) (hF V x i)
    rw [hψ i ⟨_, right⟩ ⟨_, right⟩ (mono h), hres, hres] at e
    exact (hres _ _ _).trans (e.trans (congrArg _ (hres _ _ _).symm))
  · refine (hF _ x j).trans ?_
    rw [hψ i V ⟨_, left.trans V.2⟩ left]
    exact DFunLike.congr_fun (compat j i _ _ _) _

section Glue

variable {U : X.left.Opens} {ι : Type u} (T : ι → X.left.Opens)

lemma eq_of_locally_eq_inf (hcover : U ≤ iSup T) {W : X.left.Opens} (hW : W ≤ U)
    (a a' : Γ(X.left, W))
    (h : ∀ i, restrictSections X (inf_le_left : W ⊓ T i ≤ W) a =
      restrictSections X inf_le_left a') : a = a' :=
  sections_ext_nhds X fun x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (hW hx))
    exact ⟨_, inf_le_left, ⟨hx, hi⟩, h i⟩

/-- Compatible forms on the members of a cover glue. -/
theorem TopForm.exists_gluing (hT : ∀ i, T i ≤ U) (hcover : U ≤ iSup T)
    (η : ∀ i, TopForm X (T i))
    (compat : ∀ i j, TopForm.restrict (inf_le_left : T i ⊓ T j ≤ T i) (η i) =
      TopForm.restrict (inf_le_right : T i ⊓ T j ≤ T j) (η j)) :
    ∃ ζ : TopForm X U, ∀ i, TopForm.restrict (hT i) ζ = η i := by
  classical
  let piece : ∀ {m : ℕ} (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X m}) (i : ι),
      {W' : X.left.Opens // W' ≤ T i ⊓ dimensionLocus X m} := fun W i =>
    ⟨W.1 ⊓ T i, le_inf inf_le_right ((inf_le_left.trans W.2).trans inf_le_right)⟩
  let val : ∀ {m : ℕ} (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X m})
      (_ : Fin m → vectorFields X W.1) (i : ι), Γ(X.left, W.1 ⊓ T i) := fun W v i =>
    (η i).eval _ (piece W i) fun j => restrictVectorField inf_le_left (v j)
  have hcomp : ∀ {m : ℕ} (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X m}) v (i j : ι)
      (V : X.left.Opens) (hi : V ≤ W.1 ⊓ T i) (hj : V ≤ W.1 ⊓ T j),
      restrictSections X hi (val W v i) = restrictSections X hj (val W v j) := by
    intro m W v i j V hi hj
    let V' : {W' : X.left.Opens // W' ≤ T i ⊓ T j ⊓ dimensionLocus X m} :=
      ⟨V, le_inf (le_inf (hi.trans inf_le_right) (hj.trans inf_le_right))
        (((hi.trans inf_le_left).trans W.2).trans inf_le_right)⟩
    refine ((η i).restrict_eval (W := piece W i)
      (W' := ⟨V, V'.2.trans (inf_le_inf_right _ inf_le_left)⟩) hi _).trans
      (Eq.trans ?_ ((η j).restrict_eval (W := piece W j)
        (W' := ⟨V, V'.2.trans (inf_le_inf_right _ inf_le_right)⟩) hj _).symm)
    exact congrArg (fun ξ : TopForm X (T i ⊓ T j) => ξ.eval m V'
      fun l => restrictVectorField (hi.trans inf_le_left) (v l)) (compat i j)
  have hglue : ∀ {m : ℕ} (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X m}) v,
      ∃! s : Γ(X.left, W.1), ∀ i, restrictSections X inf_le_left s = val W v i := by
    intro m W v
    refine X.left.sheaf.existsUnique_gluing' (fun i => W.1 ⊓ T i) W.1
      (fun i => homOfLE inf_le_left) (fun x hx => ?_) _ fun i j => ?_
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (W.2 hx).1)
      exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
    · exact hcomp W v i j _ inf_le_left inf_le_right
  choose F hF huniq using @hglue
  let g : ∀ (p : FormIndex X U) (i : ι), vectorFields X p.2.1 →+ vectorFields X (p.2.1 ⊓ T i) :=
    fun p i => AddMonoidHom.mk' (restrictVectorField inf_le_left) (restrictVectorField_add _)
  have hg : ∀ (p : FormIndex X U) (i : ι) (a : Γ(X.left, p.2.1)) (θ : vectorFields X p.2.1),
      g p i (a • θ) = (restrictSections X inf_le_left).toRingHom a • g p i θ :=
    fun p i a θ => restrictVectorField_smul inf_le_left a θ
  have halt : ∀ p : FormIndex X U,
      ∃ f : vectorFields X p.2.1 [⋀^Fin p.1]→ₗ[Γ(X.left, p.2.1)] Γ(X.left, p.2.1), ⇑f = F p.2 := by
    intro p
    have h i := alternating_of_piece (restrictSections X inf_le_left).toRingHom (g p i) (hg p i)
      ((η i).eval p.1 (piece p.2 i)) (F p.2) fun v => hF p.2 v i
    have sep := eq_of_locally_eq_inf T hcover (p.2.2.trans inf_le_left)
    exact ⟨⟨⟨F p.2, fun v j x y => sep _ _ fun i => (h i).1 v j x y,
      fun v j a x => sep _ _ fun i => (h i).2.1 v j a x⟩,
      fun v a b hab hne => sep _ _ fun i => (h i).2.2 v a b hab hne⟩, rfl⟩
  choose form hform using halt
  have hmem : form ∈ topForms X U := by
    intro m W W' h v
    refine ((congrArg (restrictSections X h) (congrFun (hform ⟨m, W⟩) v)).trans ?_).trans
      (congrFun (hform ⟨m, W'⟩) _).symm
    refine huniq W' _ _ fun i => ?_
    refine (restrictSections_restrictSections X h inf_le_left _).trans
      ((restrictSections_restrictSections X inf_le_left (inf_le_inf_right (T i) h) _).symm.trans ?_)
    refine (congrArg (restrictSections X (inf_le_inf_right (T i) h)) (hF W v i)).trans ?_
    refine ((η i).restrict_eval (W := piece W i) (W' := piece W' i)
      (inf_le_inf_right (T i) h) _).trans ?_
    exact congrArg _ (funext fun l => restrictVectorField_trans _ _ (v l))
  refine ⟨⟨form, hmem⟩, fun i => ?_⟩
  ext m W' v
  let W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X m} :=
    ⟨W'.1, W'.2.trans (inf_le_inf_right _ (hT i))⟩
  have hle : W'.1 ≤ T i := W'.2.trans inf_le_left
  have e := congrArg (restrictSections X (le_inf le_rfl hle : W'.1 ≤ W'.1 ⊓ T i)) (hF W v i)
  rw [restrictSections_restrictSections, restrictSections_self] at e
  refine (congrFun (hform ⟨m, W⟩) v).trans ?_
  exact e.trans ((η i).restrict_eval (W := piece W i) (W' := W') (le_inf le_rfl hle) _)

/-- Compatible operators on forms glue. -/
theorem exists_gluing_formOperators (hT : ∀ i, T i ≤ U) (hcover : U ≤ iSup T)
    (ψ : ∀ i, formOperatorsOn X (T i))
    (compat : ∀ i j, restrictFormOperators X (inf_le_left : T i ⊓ T j ≤ T i) (ψ i) =
      restrictFormOperators X (inf_le_right : T i ⊓ T j ≤ T j) (ψ j)) :
    ∃ φ : formOperatorsOn X U, ∀ i, restrictFormOperators X (hT i) φ = ψ i := by
  obtain ⟨φ, hφ, h⟩ := @exists_gluing_end k X.left.Opens ι _ _ _ (@inf_le_left _ _)
    (@inf_le_right _ _) (fun h => inf_le_inf_right _ h) (TopForm X)
    (topFormAddCommGroup X) (topFormModuleBase X) T U (@TopForm.restrict k _ X)
    (fun h r η => (TopForm.restrict_smul h _ η).trans
      (congrArg (· • TopForm.restrict h η) (AlgHom.commutes _ r)))
    (fun h h' η => TopForm.restrict_restrict h h' η) hT
    (fun V hV η ζ h => TopForm.ext_nhds fun x hx => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (hV hx))
      exact ⟨_, inf_le_left, ⟨hx, hi⟩, h i⟩)
    (fun V S => V ≤ iSup S) (fun V hV x hx => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (hV hx))
      exact Opens.mem_iSup.2 ⟨i, hx, hi⟩)
    (fun V S hS hc η h => TopForm.exists_gluing S hS hc η h)
    (fun i => (ψ i).1) (fun i => (ψ i).2)
    fun i j V hi hj => congrArg (fun φ : formOperatorsOn X (T i ⊓ T j) => φ.1 ⟨V, le_inf hi hj⟩)
      (compat i j)
  exact ⟨⟨φ, hφ⟩, fun i => Subtype.ext (funext (h i))⟩

end Glue

end ClassicalLanglands
