import Canon.AlgebraicTopology.Operad.Hochschild
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab

universe u

open CategoryTheory Opposite Simplicial
open scoped BigOperators

namespace SigmaObject.BarConstruction.Sanity

variable {A M N : SigmaObject.{u}} {hA : A.CompMonoid} {BM : hA.Bimodule M} {BN : hA.Bimodule N}

/-- The last face `B(M, A, N)₁ → B(M, A, N)₀` is `M ∘ ℓ_N`, the left action of `A` on `N`. -/
theorem face_one_zero (Bar : BarConstruction BM BN) :
    (Bar.iso 1).inv ≫ Bar.X.δ 1 ≫ (Bar.iso 0).hom = compositionMap (𝟙 M) BN.left :=
  Bar.face 0 1

/-- The face `0` of `B(M, A, N)_{s+1}` contracts `M ∘ A` by the right action of `A` on `M`:
`d₀[m; [a₁; t₁], …] = [r(m; a₁, …); t₁, …]` up to block reindexing. -/
theorem face_zero (Bar : BarConstruction BM BN) (s : ℕ) :
    AssocLaw (R := iterComposition A N s) BM.right (𝟙 _) (𝟙 _)
      ((Bar.iso (s + 1)).inv ≫ Bar.X.δ 0 ≫ (Bar.iso s).hom) := by
  exact @SigmaObject.BarConstruction.face A M N hA BM BN Bar s 0

/-- The degeneracy `s₀` inserts the unit right after `M`:
`[m; t₁, …, tₖ] ↦ [m; [η; t₁], …, [η; tₖ]]`, in every simplicial degree. -/
theorem degeneracy_zero (Bar : BarConstruction BM BN) (s : ℕ) {k : ℕ} (js : Fin k → ℕ)
    (m : M.obj k) (t : ∀ i, (iterComposition A N s).obj (js i)) :
    ((Bar.iso s).inv ≫ Bar.X.σ 0 ≫ (Bar.iso (s + 1)).hom).app _ (compositionMk js m t (.refl _)) =
      compositionMk (D := A.composition (iterComposition A N s)) js m (fun i ↦
        compositionMk (fun _ : Fin 1 ↦ js i) (hA.one.app 1 ⟨⟨⟩, rfl⟩) (fun _ ↦ t i)
          ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin (js i)).symm.trans finSigmaFinEquiv).symm)
        (.refl _) := by
  exact Bar.degeneracy s 0 js m t

/-- The right action of `A` on `B(M, A, N)₀ = M ∘ N` is `M ∘ r_N`:
`r[[m; n₁, …]; a] = [m; r_N(n₁; a…), …]` up to block reindexing. -/
theorem right_zero (Bar : BarConstruction BM BN) :
    AssocLaw (P := M) (𝟙 _)
      (compositionMap (Bar.iso 0).inv (𝟙 A) ≫ (Bar.bimod 0).right ≫ (Bar.iso 0).hom)
      BN.right (𝟙 _) := by
  have h : AssocLaw (P := M) (𝟙 _)
      (compositionMap (Bar.iso 0).inv (𝟙 A) ≫ (Bar.bimod 0).right ≫ (Bar.iso 0).hom)
      (Bar.rightT 0) (𝟙 _) := Bar.right_spec 0
  rw [Bar.rightT_zero] at h
  exact @h

/-- Relabelling along a bijection is injective. -/
theorem relabel_injective (X : SigmaObject.{u}) {m n : ℕ} (e : Fin m ≃ Fin n) :
    Function.Injective (X.relabel e) := fun x y h ↦ by
  have h' := congrArg (X.relabel e.symm) h
  rwa [← X.relabel_trans, ← X.relabel_trans, Equiv.self_trans_symm, X.relabel_refl,
    X.relabel_refl] at h'

/-- `∘` on maps preserves composition. -/
theorem compositionMap_comp {C C' C'' D D' D'' : SigmaObject.{u}} (φ : C ⟶ C') (φ' : C' ⟶ C'')
    (ψ : D ⟶ D') (ψ' : D' ⟶ D'') :
    compositionMap φ ψ ≫ compositionMap φ' ψ' = compositionMap (φ ≫ φ') (ψ ≫ ψ') :=
  SigmaObject.Hom.ext (funext fun _ ↦ ContinuousMap.ext fun x ↦ by
    induction x using Quot.ind; rfl)

/-- `∘` on maps preserves identities. -/
theorem compositionMap_id (C D : SigmaObject.{u}) :
    compositionMap (𝟙 C) (𝟙 D) = 𝟙 _ :=
  SigmaObject.Hom.ext (funext fun _ ↦ ContinuousMap.ext fun x ↦ by
    induction x using Quot.ind; rfl)

/-- The generators `[c; [dᵢ; eᵢ]]` of `P ∘ (Q ∘ R)` on which `AssocLaw` is stated. -/
def assocGen {P Q R : SigmaObject.{u}} {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ)
    (c : P.obj k) (d : ∀ i, Q.obj (js i)) (e : ∀ m, R.obj (ls m)) :
    (P.composition (Q.composition R)).obj (∑ i, ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) :=
  compositionMk (fun i ↦ ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) c (fun i ↦
    compositionMk (fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩)) (d i)
      (fun l ↦ e (finSigmaFinEquiv ⟨i, l⟩)) (.refl _)) (.refl _)

/-- Maps out of `P ∘ (Q ∘ R)` agree once they agree on the generators of `AssocLaw`. -/
theorem hom_ext_assocGen {P Q R Z : SigmaObject.{u}}
    {φ ψ : P.composition (Q.composition R) ⟶ Z}
    (h : ∀ {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) (c : P.obj k)
      (d : ∀ i, Q.obj (js i)) (e : ∀ m, R.obj (ls m)),
      φ.app _ (assocGen js ls c d e) = ψ.app _ (assocGen js ls c d e)) : φ = ψ := by
  refine SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext fun x ↦ ?_)
  induction x using Quot.ind with
  | mk a =>
  obtain ⟨⟨⟨k, js⟩, ρ⟩, c, w⟩ := a
  choose rep hrep using fun i ↦ Quot.exists_rep (w i)
  obtain rfl := funext fun i ↦ (hrep i).symm
  let kk i := (rep i).1.1.1
  let lss i : Fin (kk i) → ℕ := (rep i).1.1.2
  let ρs i : Fin (∑ l, lss i l) ≃ Fin (js i) := (rep i).1.2
  let d i : Q.obj (kk i) := (rep i).2.1
  let e i : ∀ l, R.obj (lss i l) := (rep i).2.2
  let E : Fin (∑ i, ∑ l, lss i l) ≃ Fin (∑ i, js i) := finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongr (β₂ := fun i ↦ Fin (js i)) (.refl _) ρs).trans finSigmaFinEquiv)
  let Dbl := compositionMk (C := P) (D := Q.composition R) (fun i ↦ ∑ l, lss i l) c
    (fun i ↦ compositionMk (lss i) (d i) (e i) (.refl _)) (.refl _)
  have hx : (Quot.mk _ ⟨⟨⟨k, js⟩, ρ⟩, c, fun i ↦ Quot.mk _ (rep i)⟩ :
      (P.composition (Q.composition R)).obj n) =
      (P.composition (Q.composition R)).relabel (E.trans ρ) Dbl :=
    Quot.sound ⟨E, ⟨.refl _, ρs, rfl, (P.relabel_refl c).symm, fun _ ↦ rfl⟩, rfl⟩
  rw [hx, φ.map_relabel, ψ.map_relabel]
  congr 1
  have key : ∀ g : (Σ i, Fin (kk i)) → (Σ i, Fin (kk i)), g = id →
      φ.app _ (compositionMk (C := P) (D := Q.composition R)
        (fun i ↦ ∑ l, lss (g ⟨i, l⟩).1 (g ⟨i, l⟩).2) c (fun i ↦
          compositionMk (fun l ↦ lss (g ⟨i, l⟩).1 (g ⟨i, l⟩).2) (d i)
            (fun l ↦ e (g ⟨i, l⟩).1 (g ⟨i, l⟩).2) (.refl _)) (.refl _)) =
      ψ.app _ (compositionMk (C := P) (D := Q.composition R)
        (fun i ↦ ∑ l, lss (g ⟨i, l⟩).1 (g ⟨i, l⟩).2) c (fun i ↦
          compositionMk (fun l ↦ lss (g ⟨i, l⟩).1 (g ⟨i, l⟩).2) (d i)
            (fun l ↦ e (g ⟨i, l⟩).1 (g ⟨i, l⟩).2) (.refl _)) (.refl _)) →
      φ.app _ Dbl = ψ.app _ Dbl := by
    rintro g rfl hg
    exact hg
  exact key (fun x ↦ finSigmaFinEquiv.symm (finSigmaFinEquiv x))
    (funext fun x ↦ finSigmaFinEquiv.symm_apply_apply x)
    (h kk (fun m ↦ lss (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2) c d
      (fun m ↦ e (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2))

/-- A left action pinned by `AssocLaw` commutes with `M ∘ ψ`. -/
theorem assocLaw_left_comp {A M T T' : SigmaObject.{u}} (ℓ : A.composition M ⟶ M)
    {L : A.composition (M.composition T) ⟶ M.composition T}
    {L' : A.composition (M.composition T') ⟶ M.composition T'}
    (hL : AssocLaw (R := T) ℓ (𝟙 _) (𝟙 _) L) (hL' : AssocLaw (R := T') ℓ (𝟙 _) (𝟙 _) L')
    (ψ : T ⟶ T') :
    L ≫ compositionMap (𝟙 M) ψ = compositionMap (𝟙 A) (compositionMap (𝟙 M) ψ) ≫ L' := by
  refine hom_ext_assocGen fun js ls c d e ↦ relabel_injective _ (finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrRight fun i ↦
      (finSigmaFinEquiv (n := fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩))).symm).trans
    ((Equiv.sigmaAssoc fun i l ↦ Fin (ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
    ((Equiv.sigmaCongrLeft (β := fun m ↦ Fin (ls m)) finSigmaFinEquiv).trans
    finSigmaFinEquiv)))) ?_
  calc _ = (compositionMap (𝟙 M) ψ).app _ (_ : (M.composition T).obj _) :=
        ((compositionMap (𝟙 M) ψ).map_relabel _ _).symm
    _ = (compositionMap (𝟙 M) ψ).app _
          (compositionMk ls (ℓ.app _ (compositionMk js c d (.refl _))) e (.refl _)) :=
        congrArg _ (hL js ls c d e).symm
    _ = _ := hL' js ls c d fun m ↦ ψ.app _ (e m)

/-- A face `j + 1` is `P ∘ ψ` for some `ψ`. -/
theorem exists_of_isBarFaceSucc {A N : SigmaObject.{u}} {μ : A.composition A ⟶ A}
    {ℓN : A.composition N ⟶ N} {P : SigmaObject.{u}} {s : ℕ} {j : Fin (s + 1)}
    {φ : P.composition (iterComposition A N (s + 1)) ⟶ P.composition (iterComposition A N s)}
    (h : IsBarFaceSucc μ ℓN P s j φ) :
    ∃ ψ : iterComposition A N (s + 1) ⟶ iterComposition A N s, φ = compositionMap (𝟙 P) ψ := by
  cases s with
  | zero => exact ⟨ℓN, h⟩
  | succ s => obtain ⟨ψ, h1, -⟩ := h; exact ⟨ψ, h1⟩

/-- The faces `δ (j + 1)` of `B(M, A, N)` (the multiplications of `A` and the action on `N`) are
maps of left `A`-modules for the level bimodules `bimod`: `ℓ ≫ δ = (A ∘ δ) ≫ ℓ`. -/
theorem left_comp_δ_succ (Bar : BarConstruction BM BN) (s : ℕ) (j : Fin (s + 1)) :
    (Bar.bimod (s + 1)).left ≫ Bar.X.δ j.succ =
      compositionMap (𝟙 A) (Bar.X.δ j.succ) ≫ (Bar.bimod s).left := by
  obtain ⟨ψ, hψ⟩ := exists_of_isBarFaceSucc (Bar.face s j.succ)
  have core := assocLaw_left_comp BM.left (Bar.left_spec (s + 1)) (Bar.left_spec s) ψ
  rw [← hψ] at core
  have hB : ∀ t, (Bar.bimod t).left = compositionMap (𝟙 A) (Bar.iso t).hom ≫
      (compositionMap (𝟙 A) (Bar.iso t).inv ≫ (Bar.bimod t).left ≫ (Bar.iso t).hom) ≫
        (Bar.iso t).inv := fun t ↦ by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, compositionMap_comp, Iso.hom_inv_id, Category.id_comp,
      compositionMap_id, Category.id_comp]
  have hX : Bar.X.δ j.succ = (Bar.iso (s + 1)).hom ≫
      ((Bar.iso (s + 1)).inv ≫ Bar.X.δ j.succ ≫ (Bar.iso s).hom) ≫ (Bar.iso s).inv := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  conv_lhs => rw [hB (s + 1), hX]
  conv_rhs => rw [hB s, hX]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% core]
  simp only [← Category.assoc]
  congr 3
  simp only [Category.assoc, compositionMap_comp, Iso.inv_hom_id, Category.comp_id]

/-- `C` is shaped like the unit `I`: empty off arity `1`, at most one point in each arity,
a point in arity `1`. -/
structure UnitLike (C : SigmaObject.{u}) : Prop where
  arity : ∀ n, C.obj n → n = 1
  sub : ∀ n, Subsingleton (C.obj n)
  pt : Nonempty (C.obj 1)

/-- The unit `I` is shaped like `I`. -/
theorem unitLike_unit : UnitLike unit.{u} where
  arity _ x := x.2
  sub _ := ⟨fun _ _ ↦ Subtype.ext rfl⟩
  pt := ⟨⟨⟨⟩, rfl⟩⟩

/-- Being shaped like `I` transports along isomorphisms. -/
theorem UnitLike.of_iso {C D : SigmaObject.{u}} (e : C ≅ D) (hD : UnitLike D) : UnitLike C where
  arity n x := hD.arity n (e.hom.app n x)
  sub n := ⟨fun x y ↦ by
    have hx := congrArg (fun φ : C ⟶ C ↦ φ.app n x) e.hom_inv_id
    have hy := congrArg (fun φ : C ⟶ C ↦ φ.app n y) e.hom_inv_id
    exact hx.symm.trans ((congrArg (e.inv.app n) ((hD.sub n).elim (e.hom.app n x)
      (e.hom.app n y))).trans hy)⟩
  pt := ⟨e.inv.app 1 hD.pt.some⟩

/-- `C ∘ D` is shaped like `I` when `C` and `D` are. -/
theorem UnitLike.composition {C D : SigmaObject.{u}} (hC : UnitLike C) (hD : UnitLike D) :
    UnitLike (C.composition D) where
  arity n x := by
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := a
      obtain rfl := hC.arity k c
      have h1 : ∑ i, js i = 1 := by rw [Fin.sum_univ_one]; exact hD.arity _ (d 0)
      exact (Fin.equiv_iff_eq.mp ⟨ρ⟩).symm.trans h1
  sub n := ⟨fun x y ↦ by
    induction x using Quot.ind with
    | mk a =>
    induction y using Quot.ind with
    | mk b =>
      obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := a
      obtain ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ := b
      obtain rfl := hC.arity k c
      obtain rfl := hC.arity k' c'
      obtain rfl : js = fun _ ↦ 1 := funext fun i ↦ hD.arity _ (d i)
      obtain rfl : js' = fun _ ↦ 1 := funext fun i ↦ hD.arity _ (d' i)
      obtain rfl : n = 1 := (Fin.equiv_iff_eq.mp ⟨ρ⟩).symm.trans (by simp)
      obtain rfl := (hC.sub 1).elim c c'
      obtain rfl : d = d' := funext fun i ↦ (hD.sub 1).elim _ _
      obtain rfl : ρ = ρ' := Equiv.ext fun _ ↦ Subsingleton.elim _ _
      rfl⟩
  pt := by
    obtain ⟨c⟩ := hC.pt
    obtain ⟨d⟩ := hD.pt
    exact ⟨compositionMk (fun _ : Fin 1 ↦ 1) c (fun _ ↦ d) (finCongr (by simp))⟩

/-- A Σ-object shaped like `I` is isomorphic to `I`. -/
theorem UnitLike.nonempty_iso {C : SigmaObject.{u}} (h : UnitLike C) : Nonempty (C ≅ unit.{u}) :=
  ⟨{hom := ⟨fun n ↦ ⟨fun x ↦ ⟨⟨⟩, h.arity n x⟩, continuous_of_const fun _ _ ↦ rfl⟩,
        fun _ _ ↦ rfl⟩
    inv := ⟨fun n ↦ ⟨fun x ↦ cast (congrArg C.obj x.2.symm) h.pt.some,
        continuous_of_const fun _ _ ↦ (h.sub n).elim _ _⟩, fun _ _ ↦ (h.sub _).elim _ _⟩
    hom_inv_id := Hom.ext (funext fun n ↦ ContinuousMap.ext fun _ ↦ (h.sub n).elim _ _)
    inv_hom_id := Hom.ext (funext fun n ↦ ContinuousMap.ext fun _ ↦
      (unitLike_unit.sub n).elim _ _)}⟩

/-- `I^{∘s} ∘ I` is shaped like `I`. -/
theorem unitLike_iterComposition (s : ℕ) : UnitLike (iterComposition unit.{u} unit.{u} s) := by
  induction s with
  | zero => exact unitLike_unit
  | succ s ih => exact unitLike_unit.composition ih

/-- Every level of a bar resolution of the unit `∘`-monoid is shaped like `I`. -/
theorem unitLike_barResolution (hI : unit.{u}.CompMonoid) (R : hI.BarResolution) (s : ℕ) :
    UnitLike (R.X _⦋s⦌) :=
  UnitLike.of_iso (R.iso s) (unitLike_unit.composition (unitLike_iterComposition s))

/-- Test (Rezk §23.4, Ex. 23.6): for the trivial operad `I`, `B(I, I, I)` is constant, every
level isomorphic to `I`. -/
theorem nonempty_iso_unit (hI : unit.{u}.CompMonoid) (R : hI.BarResolution) (s : ℕ) :
    Nonempty (R.X _⦋s⦌ ≅ unit.{u}) :=
  (unitLike_barResolution hI R s).nonempty_iso

end SigmaObject.BarConstruction.Sanity

namespace SigmaObject.CompMonoid.HochschildComplex.Sanity

/-- The identity map of an operad. -/
def idHom (B : UnreducedOperad.{u}) : B.Hom B :=
  ⟨fun _ ↦ .id _, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The trivial coefficient system `id : B → B` (every fibre the zero group). -/
def trivialSystem (B : UnreducedOperad.{u}) : B.CoefficientSystem where
  N := B
  p := idHom B
  zero := idHom B
  neg := idHom B
  add x _ := x
  p_zero _ _ := rfl
  p_neg _ _ := rfl
  p_add _ _ _ := rfl
  continuousOn_add _ := continuous_fst.continuousOn
  relabel_add _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ _ := rfl
  add_assoc _ _ _ _ _ := rfl
  add_comm _ _ h := h
  zero_add _ := rfl
  neg_add_cancel _ := rfl

variable {A : SigmaObject.{u}} {hA : A.CompMonoid} {R : hA.BarResolution}
  {B : UnreducedOperad.{u}} {f : hA.OperadHom B}

/-- Degenerate: with the trivial coefficient system `B → B` (zero fibres), `HHˢ(A, N) = 0` for
every `s`. -/
theorem hochschildCohomology_trivial (K : HochschildComplex R f (trivialSystem B)) (s : ℕ) :
    Limits.IsZero (hochschildCohomology K s) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  have : Subsingleton (HochschildCochain (R.bimod s) (R.ε.app (op ⦋s⦌)) f (trivialSystem B)) :=
    ⟨fun g h ↦ HochschildCochain.ext (SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext
      fun x ↦ (g.over n x).trans (h.over n x).symm))⟩
  have : Subsingleton (K.C.obj ⦋s⦌) := (K.cochain s).subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton (K.C.obj ⦋s⦌)

/-- The zero of the cochain group `Cˢ` is the zero section over `B`: `x ↦ z(f(ε x))`. -/
theorem cochain_zero {N : B.CoefficientSystem} (K : HochschildComplex R f N) (s n : ℕ)
    (x : (R.X _⦋s⦌).obj n) :
    (K.cochain s 0).hom.app n x =
      N.zero.app n (f.toHom.app n ((R.ε.app (op ⦋s⦌)).app n x)) := by
  have h0 := K.cochain_add s 0 0 n x
  rw [add_zero] at h0
  have e1 := N.neg_add_cancel ((K.cochain s 0).hom.app n x)
  have e2 := N.zero_add ((K.cochain s 0).hom.app n x)
  have e3 := N.add_assoc (N.neg.app n ((K.cochain s 0).hom.app n x))
    ((K.cochain s 0).hom.app n x) ((K.cochain s 0).hom.app n x) (N.p_neg n _) rfl
  rw [← h0, e1, e2, (K.cochain s 0).over n x] at e3
  exact e3

open SigmaObject.BarConstruction.Sanity

/-- `∑_{i < k} (-1)ⁱ` is `0` for even `k` and `1` for odd `k`. -/
theorem sum_neg_one_pow (m : ℕ) :
    ∑ i : Fin (2 * m), (-1 : ℤ) ^ (i : ℕ) = 0 ∧ ∑ i : Fin (2 * m + 1), (-1 : ℤ) ^ (i : ℕ) = 1 := by
  simp only [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℤ) ^ i)]
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    have o : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have e : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    rw [h2, Finset.sum_range_succ, ih.2, Finset.sum_range_succ, Finset.sum_range_succ, ih.2, o, e]
    norm_num

/-- Over a bar resolution of `I`, all cosimplicial operators `Cˢ → Cᵗ` coincide. -/
theorem map_eq_of_unit {hI : unit.{u}.CompMonoid} {R : hI.BarResolution}
    {B : UnreducedOperad.{u}} {f : hI.OperadHom B} {N : B.CoefficientSystem}
    (K : HochschildComplex R f N) {s t : ℕ} (θ θ' : ⦋s⦌ ⟶ ⦋t⦌) :
    K.C.map θ = K.C.map θ' := by
  refine AddCommGrpCat.ext fun g ↦ (K.cochain t).injective (HochschildCochain.ext ?_)
  rw [K.cochain_map, K.cochain_map]
  exact SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext fun x ↦
    congrArg ((K.cochain s g).hom.app n) (((unitLike_barResolution hI R s).sub n).elim _ _))

/-- Test (Rezk Ex. 23.6): `HHˢ(I, N) = 0` for `s > 0`. -/
theorem hochschildCohomology_unit {hI : unit.{u}.CompMonoid} {R : hI.BarResolution}
    {B : UnreducedOperad.{u}} {f : hI.OperadHom B} {N : B.CoefficientSystem}
    (K : HochschildComplex R f N) (s : ℕ) (hs : 0 < s) :
    Limits.IsZero (hochschildCohomology K s) := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hδ : ∀ t (i : Fin (t + 2)), K.C.δ i = K.C.δ 0 := fun t i ↦ map_eq_of_unit K _ _
  have hd : ∀ t, AlgebraicTopology.AlternatingCofaceMapComplex.objD K.C t =
      (∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ)) • K.C.δ 0 := fun t ↦ by
    rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hδ t i]
  have hσδ : ∀ t, K.C.σ 0 ≫ K.C.δ 0 = 𝟙 (K.C.obj ⦋t + 1⦌) := fun t ↦ by
    rw [CosimplicialObject.σ, CosimplicialObject.δ, ← K.C.map_comp, ← K.C.map_id]
    exact map_eq_of_unit K _ _
  have hδσ : ∀ t, K.C.δ 0 ≫ K.C.σ 0 = 𝟙 (K.C.obj ⦋t⦌) := fun t ↦ by
    rw [CosimplicialObject.σ, CosimplicialObject.δ, ← K.C.map_comp, ← K.C.map_id]
    exact map_eq_of_unit K _ _
  let Kc := (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj K.C
  have hKd : ∀ t, Kc.d t (t + 1) = (∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ)) • K.C.δ 0 :=
    fun t ↦ (CochainComplex.of_d _ _ t).trans (hd t)
  refine HomologicalComplex.ExactAt.isZero_homology ?_
  rw [HomologicalComplex.exactAt_iff' Kc s (s + 1) (s + 2) (by simp) (by simp)]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s
  ·
    have c0 : ∑ i : Fin (2 * m + 2), (-1 : ℤ) ^ (i : ℕ) = 0 := (sum_neg_one_pow (m + 1)).1
    have c1 : ∑ i : Fin (2 * m + 1 + 2), (-1 : ℤ) ^ (i : ℕ) = 1 := by
      have h := (sum_neg_one_pow (m + 1)).2
      rwa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring] at h
    have hf : Kc.d (2 * m) (2 * m + 1) = 0 := by rw [hKd, c0, zero_smul]; rfl
    have hg : Kc.d (2 * m + 1) (2 * m + 1 + 1) = K.C.δ 0 := by rw [hKd, c1, one_smul]
    rw [ShortComplex.exact_iff_mono _ hf]
    change Mono (Kc.d (2 * m + 1) (2 * m + 1 + 1))
    rw [hg]
    exact (SplitMono.mk (K.C.σ 0) (hδσ (2 * m + 1))).mono
  ·
    have c1 : ∑ i : Fin (2 * m + 1 + 2), (-1 : ℤ) ^ (i : ℕ) = 1 := by
      have h := (sum_neg_one_pow (m + 1)).2
      rwa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring] at h
    have c0 : ∑ i : Fin (2 * m + 1 + 1 + 2), (-1 : ℤ) ^ (i : ℕ) = 0 := by
      have h := (sum_neg_one_pow (m + 2)).1
      rwa [show 2 * (m + 2) = 2 * m + 1 + 1 + 2 by ring] at h
    have hf : Kc.d (2 * m + 1) (2 * m + 1 + 1) = K.C.δ 0 := by rw [hKd, c1, one_smul]
    have hg : Kc.d (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) = 0 := by
      rw [hKd, c0, zero_smul]; rfl
    rw [ShortComplex.exact_iff_epi _ hg]
    change Epi (Kc.d (2 * m + 1) (2 * m + 1 + 1))
    rw [hf]
    exact (SplitEpi.mk (K.C.σ 0) (hσδ (2 * m + 1))).epi

end SigmaObject.CompMonoid.HochschildComplex.Sanity

