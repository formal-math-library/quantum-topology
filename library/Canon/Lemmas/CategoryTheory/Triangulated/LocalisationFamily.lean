import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Commuting localisations of a triangulated category

A triangulated subcategory `P` gives a localisation if every object sits in a triangle between an
object of `P` and one right orthogonal to `P`. It preserves `Q` if the local part of an object of
`Q` lies in `Q`. If two such subcategories preserve one another, their intersection gives a
localisation, whose local objects are the extensions of the two kinds of local objects. For a
finite family of opens of a scheme this makes the localisation on their union, with no reference
to sheaves on that union.

## Main results

* `CategoryTheory.Triangulated.hasLocalTriangles_inf`: the intersection gives a localisation.
* `CategoryTheory.Triangulated.hasLocalTriangles_kernelOn`: so does a finite family.
* `CategoryTheory.Triangulated.isClosedUnderColimitsOfShape_kernelOn`: its local objects are
  closed under coproducts if those of each member are.
-/

universe w v u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Every object is an extension of an object right orthogonal to `P` by an object of `P`. -/
def HasLocalTriangles (P : ObjectProperty C) : Prop :=
  ∀ M : C, ∃ (k n : C) (f : k ⟶ M) (g : M ⟶ n) (h : n ⟶ k⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang C ∧ P k ∧ P.rightOrthogonal n

/-- The localisation at `P` maps `Q` into itself. -/
def PreservesKernel (P Q : ObjectProperty C) : Prop :=
  ∀ T ∈ distTriang C, P T.obj₁ → P.rightOrthogonal T.obj₃ → Q T.obj₂ → Q T.obj₃

variable {P Q : ObjectProperty C} [P.IsTriangulated] [Q.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms]

omit [Q.IsTriangulated] [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] in
/-- Two local triangles of one object have isomorphic first vertices. -/
lemma nonempty_iso_of_local_triangles {k k' M n n' : C} {f : k ⟶ M} {g : M ⟶ n}
    {h : n ⟶ k⟦(1 : ℤ)⟧} {f' : k' ⟶ M} {g' : M ⟶ n'} {h' : n' ⟶ k'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hk : P k) (hn : P.rightOrthogonal n)
    (hT' : Triangle.mk f' g' h' ∈ distTriang C) (hk' : P k') (hn' : P.rightOrthogonal n') :
    Nonempty (k ≅ k') := by
  obtain ⟨φ, hφ⟩ : ∃ φ : k ⟶ k', f = φ ≫ f' :=
    Triangle.coyoneda_exact₂ _ hT' f (hn' _ hk)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : k' ⟶ k, f' = ψ ≫ f := Triangle.coyoneda_exact₂ _ hT f' (hn _ hk')
  have inj : ∀ {a b m : C} {u : b ⟶ M} {v : M ⟶ m} {x : m ⟶ b⟦(1 : ℤ)⟧},
      Triangle.mk u v x ∈ distTriang C → P.rightOrthogonal m → P a →
        ∀ α : a ⟶ b, α ≫ u = 0 → α = 0 := by
    intro a b m u v x hd hm ha α hα
    obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hd) α hα
    exact hβ.trans ((congrArg (· ≫ _) (P.rightOrthogonal.le_shift (-1 : ℤ) _ hm β ha)).trans
      zero_comp)
  refine ⟨⟨φ, ψ, sub_eq_zero.1 (inj hT hn hk _ ?_), sub_eq_zero.1 (inj hT' hn' hk' _ ?_)⟩⟩
  · rw [Preadditive.sub_comp, assoc, ← hψ, ← hφ, id_comp, sub_self]
  · rw [Preadditive.sub_comp, assoc, ← hφ, ← hψ, id_comp, sub_self]

omit [P.IsClosedUnderIsomorphisms] in
/-- It suffices to find, for each object of `Q`, one local triangle with third vertex in `Q`. -/
lemma PreservesKernel.of_exists
    (h : ∀ M, Q M → ∃ (k n : C) (f : k ⟶ M) (g : M ⟶ n) (h : n ⟶ k⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ P k ∧ P.rightOrthogonal n ∧ Q n) :
    PreservesKernel P Q := fun T hT h₁ h₃ h₂ => by
  obtain ⟨k, n, f, g, d, hd, hk, hn, hn'⟩ := h _ h₂
  obtain ⟨e⟩ := nonempty_iso_of_local_triangles hd hk hn (f' := T.mor₁) (g' := T.mor₂)
    (h' := T.mor₃) hT h₁ h₃
  exact Q.ext_of_isTriangulatedClosed₃ _ hT
    (Q.prop_of_iso e (Q.ext_of_isTriangulatedClosed₁ _ hd h₂ hn')) h₂

omit [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] in
/-- An object of `Q` orthogonal to `P ⊓ Q` is orthogonal to `P`. -/
theorem rightOrthogonal_of_inf (hP : HasLocalTriangles P) (hPQ : PreservesKernel P Q) {M : C}
    (hM : Q M) (hM' : (P ⊓ Q).rightOrthogonal M) : P.rightOrthogonal M := fun z φ hz => by
  obtain ⟨k, n, f, g, h, hT, hk, hn⟩ := hP M
  have hf : f = 0 :=
    hM' f ⟨hk, Q.ext_of_isTriangulatedClosed₁ _ hT hM (hPQ _ hT hk hn hM)⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : z ⟶ k, φ = χ ≫ f := Triangle.coyoneda_exact₂ _ hT φ (hn _ hz)
  rw [hχ, hf, comp_zero]

omit [Q.IsClosedUnderIsomorphisms] in
/-- Localisation at `P` maps objects local for `Q` to such objects. -/
theorem rightOrthogonal_obj₃ (hQ : HasLocalTriangles Q) (hQP : PreservesKernel Q P)
    {T : Triangle C} (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₃ : P.rightOrthogonal T.obj₃)
    (h₂ : Q.rightOrthogonal T.obj₂) : Q.rightOrthogonal T.obj₃ := fun z φ hz => by
  obtain ⟨a, b, ι, p, q, hS, ha, hb⟩ := hQ T.obj₁
  have ha' : P a := P.ext_of_isTriangulatedClosed₁ _ hS h₁ (hQP _ hS ha hb h₁)
  have hι : ι⟦(1 : ℤ)⟧' = 0 := by
    obtain ⟨θ, hθ⟩ := Triangle.coyoneda_exact₁ _ hT (ι⟦(1 : ℤ)⟧' ) (by
      rw [← Functor.map_comp, h₂ (ι ≫ T.mor₁) ha, Functor.map_zero])
    exact hθ.trans ((congrArg (· ≫ _) (h₃ θ (P.le_shift (1 : ℤ) _ ha'))).trans zero_comp)
  have hφ : φ ≫ T.mor₃ = 0 := by
    have h0 : (φ ≫ T.mor₃) ≫ (-p⟦(1 : ℤ)⟧' ) = 0 :=
      Q.rightOrthogonal.le_shift (1 : ℤ) _ hb _ hz
    obtain ⟨ψ, hψ⟩ : ∃ ψ, φ ≫ T.mor₃ = ψ ≫ (-ι⟦(1 : ℤ)⟧' ) :=
      Triangle.coyoneda_exact₃ _ (rot_of_distTriang _ (rot_of_distTriang _ hS)) _ h0
    rw [hψ, hι, neg_zero, comp_zero]
  obtain ⟨χ, hχ⟩ := Triangle.coyoneda_exact₃ _ hT φ hφ
  exact hχ.trans ((congrArg (· ≫ _) (h₂ χ hz)).trans zero_comp)

variable [IsTriangulated C]

omit [P.IsTriangulated] [Q.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  [Q.IsClosedUnderIsomorphisms] [IsTriangulated C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasShift C ℤ] in
lemma rightOrthogonal_inf_of_right {M : C} (hM : Q.rightOrthogonal M) :
    (P ⊓ Q).rightOrthogonal M := fun _ f h => hM f h.2

omit [P.IsTriangulated] [Q.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  [Q.IsClosedUnderIsomorphisms] [IsTriangulated C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasShift C ℤ] in
lemma rightOrthogonal_inf_of_left {M : C} (hM : P.rightOrthogonal M) :
    (P ⊓ Q).rightOrthogonal M := fun _ f h => hM f h.1

omit [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] in
/-- **Localisations glue**: the intersection of two kernels preserved by each other's localisation
is the kernel of a localisation. -/
theorem exists_local_triangle_inf (hP : HasLocalTriangles P) (hQ : HasLocalTriangles Q)
    (hPQ : PreservesKernel P Q) (M : C) :
    ∃ (k' M' : C) (f' : k' ⟶ M) (g' : M ⟶ M') (h' : M' ⟶ k'⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ distTriang C ∧ (P ⊓ Q) k' ∧ (P ⊓ Q).rightOrthogonal M' ∧
      ∀ (R : ObjectProperty C) [R.IsTriangulated] [R.IsClosedUnderIsomorphisms],
        PreservesKernel P R → PreservesKernel Q R → R M → R M' := by
  obtain ⟨k, n, f, g, h, hT, hk, hn⟩ := hQ M
  obtain ⟨k', x, a, b, c, hS, hk', hx⟩ := hP k
  obtain ⟨M', v, w, hU⟩ := distinguished_cocone_triangle (a ≫ f)
  let O := someOctahedron rfl hS hT hU
  refine ⟨k', M', a ≫ f, v, w, hU, ⟨hk', Q.ext_of_isTriangulatedClosed₁ _ hS hk
    (hPQ _ hS hk' hx hk)⟩, (P ⊓ Q).rightOrthogonal.ext_of_isTriangulatedClosed₂ _ O.mem
      (rightOrthogonal_inf_of_left hx) (rightOrthogonal_inf_of_right hn), ?_⟩
  intro R _ _ hPR hQR hM
  have hn' : R n := hQR _ hT hk hn hM
  exact R.ext_of_isTriangulatedClosed₂ _ O.mem
    (hPR _ hS hk' hx (R.ext_of_isTriangulatedClosed₁ _ hT hM hn')) hn'

omit [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] in
/-- The intersection of the kernels gives a localisation. -/
theorem hasLocalTriangles_inf (hP : HasLocalTriangles P) (hQ : HasLocalTriangles Q)
    (hPQ : PreservesKernel P Q) : HasLocalTriangles (P ⊓ Q) := fun M => by
  obtain ⟨k', M', f', g', h', hT, hk, hM, -⟩ := exists_local_triangle_inf hP hQ hPQ M
  exact ⟨k', M', f', g', h', hT, hk, hM⟩

/-- The localisation at the intersection preserves what both localisations preserve. -/
theorem preservesKernel_inf (hP : HasLocalTriangles P) (hQ : HasLocalTriangles Q)
    (hPQ : PreservesKernel P Q) {R : ObjectProperty C} [R.IsTriangulated]
    [R.IsClosedUnderIsomorphisms] (hPR : PreservesKernel P R) (hQR : PreservesKernel Q R) :
    PreservesKernel (P ⊓ Q) R := .of_exists fun M hM => by
  obtain ⟨k', M', f', g', h', hT, hk, hM', hR⟩ := exists_local_triangle_inf hP hQ hPQ M
  exact ⟨k', M', f', g', h', hT, hk, hM', hR R hPR hQR hM⟩

omit [P.IsClosedUnderIsomorphisms] [IsTriangulated C] in
/-- The local objects of the intersection are closed under coproducts if both kinds are. -/
theorem isClosedUnderColimitsOfShape_inf (hP : HasLocalTriangles P) (hQ : HasLocalTriangles Q)
    (hPQ : PreservesKernel P Q) (J : Type w) [HasColimitsOfShape (Discrete J) C]
    [P.rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J)] :
    (P ⊓ Q).rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J) := by
  refine ⟨fun W ⟨p⟩ => ?_⟩
  let N : J → C := fun j => p.diag.obj ⟨j⟩
  have hN : ∀ j, (P ⊓ Q).rightOrthogonal (N j) := fun j => p.prop_diag_obj ⟨j⟩
  choose k n f g h hT hk hn using fun j => hQ (N j)
  have hk' : ∀ j, P.rightOrthogonal (k j) := fun j =>
    rightOrthogonal_of_inf hP hPQ (hk j)
      ((P ⊓ Q).rightOrthogonal.ext_of_isTriangulatedClosed₁ _ (hT j) (hN j)
        (rightOrthogonal_inf_of_right (hn j)))
  obtain ⟨Z, a, b, hZ, hz⟩ := CompactLocalizing.trW_sigmaMap P.rightOrthogonal g
    fun j => ObjectProperty.trW.mk _ (rot_of_distTriang _ (hT j))
      (P.rightOrthogonal.le_shift (1 : ℤ) _ (hk' j))
  have h₁ : (P ⊓ Q).rightOrthogonal (∐ N) :=
    (P ⊓ Q).rightOrthogonal.ext_of_isTriangulatedClosed₁ _ hZ
      (rightOrthogonal_inf_of_right (Q.rightOrthogonal.prop_colimit (Discrete.functor n) fun j => hn j.as))
      (rightOrthogonal_inf_of_left hz)
  exact (P ⊓ Q).rightOrthogonal.prop_of_iso ((coproductIsCoproduct N).coconePointsIsoOfNatIso
    p.isColimit (Discrete.natIso fun _ => Iso.refl _)) h₁

section Family

variable {ι : Type*} (K : ι → ObjectProperty C)

/-- The objects in all the kernels indexed by a finite set. -/
def kernelOn (s : Finset ι) : ObjectProperty C := fun X => ∀ i ∈ s, K i X

omit [IsTriangulated C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive C] [HasShift C ℤ] in
lemma kernelOn_insert [DecidableEq ι] (i : ι) (s : Finset ι) :
    kernelOn K (insert i s) = K i ⊓ kernelOn K s := by
  ext M
  exact Finset.forall_mem_insert _ _ _

variable [∀ i, (K i).IsTriangulated] [∀ i, (K i).IsClosedUnderIsomorphisms]

instance (s : Finset ι) : (kernelOn K s).IsClosedUnderIsomorphisms :=
  ⟨fun e h i hi => (K i).prop_of_iso e (h i hi)⟩

instance (s : Finset ι) : (kernelOn K s).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun i _ => (K i).prop_of_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun _ hM i hi => (K i).le_shift n _ (hM i hi)⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ i hi =>
    (K i).ext_of_isTriangulatedClosed₂ _ hT (h₁ i hi) (h₃ i hi)

omit [IsTriangulated C] [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [∀ i, (K i).IsTriangulated]
  [∀ i, (K i).IsClosedUnderIsomorphisms] in
/-- A localisation preserving each kernel preserves their intersection. -/
lemma preservesKernel_kernelOn (hcomm : ∀ i, PreservesKernel P (K i)) (s : Finset ι) :
    PreservesKernel P (kernelOn K s) := fun T hT h₁ h₃ h₂ i hi => hcomm i T hT h₁ h₃ (h₂ i hi)

variable (hK : ∀ i, HasLocalTriangles (K i)) (hcomm : ∀ i j, PreservesKernel (K i) (K j))

include hK hcomm

lemma hasLocalTriangles_kernelOn_and (s : Finset ι) :
    HasLocalTriangles (kernelOn K s) ∧ ∀ j, PreservesKernel (kernelOn K s) (K j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun M => ⟨M, 0, 𝟙 _, 0, 0, contractible_distinguished M, by simp [kernelOn],
      fun _ f _ => (isZero_zero C).eq_of_tgt f 0⟩, fun j _ _ _ h₃ _ => ?_⟩
    exact (K j).prop_of_isZero ((IsZero.iff_id_eq_zero _).2 (h₃ _ (by simp [kernelOn])))
  | insert i s _ ih =>
    rw [kernelOn_insert]
    have hPQ := preservesKernel_kernelOn K (P := K i) (hcomm i) s
    exact ⟨hasLocalTriangles_inf (hK i) ih.1 hPQ,
      fun j => preservesKernel_inf (hK i) ih.1 hPQ (hcomm i j) (ih.2 j)⟩

/-- **A finite family of commuting localisations gives a localisation.** -/
theorem hasLocalTriangles_kernelOn (s : Finset ι) : HasLocalTriangles (kernelOn K s) :=
  (hasLocalTriangles_kernelOn_and K hK hcomm s).1

/-- The localisation of a finite family preserves each kernel. -/
theorem preservesKernel_of_kernelOn (s : Finset ι) (j : ι) :
    PreservesKernel (kernelOn K s) (K j) :=
  (hasLocalTriangles_kernelOn_and K hK hcomm s).2 j

/-- The local objects of a finite family are closed under coproducts. -/
theorem isClosedUnderColimitsOfShape_kernelOn (s : Finset ι) (J : Type w)
    [HasColimitsOfShape (Discrete J) C]
    [∀ i, (K i).rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J)] :
    (kernelOn K s).rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun W ⟨p⟩ X f _ => ?_⟩
    have : IsZero W := (IsZero.iff_id_eq_zero _).2 (p.isColimit.hom_ext fun j =>
      ((IsZero.iff_id_eq_zero _).2 (p.prop_diag_obj j _ (by simp [kernelOn]))).eq_of_src _ _)
    exact this.eq_of_tgt _ _
  | insert i s _ ih =>
    rw [kernelOn_insert]
    have := ih
    exact isClosedUnderColimitsOfShape_inf (hK i) (hasLocalTriangles_kernelOn K hK hcomm s)
      (preservesKernel_kernelOn K (hcomm i) s) J

end Family

end CategoryTheory.Triangulated
