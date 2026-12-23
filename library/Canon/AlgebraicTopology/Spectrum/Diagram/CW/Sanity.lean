import Canon.AlgebraicTopology.Spectrum.Diagram.CW
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

universe u

open CategoryTheory Limits HomotopicalAlgebra TopCat

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The constant map to the basepoints, an endomorphism of any `D`-spectrum. -/
def toBase (X : MatrixGroupSpectrum.{u} ℝ G) : X ⟶ X :=
  ⟨fun n _ => X.base n, fun _ => continuous_const, fun _ => rfl,
    fun n A _ => (X.act_base n A).symm, fun n m k h _ v => (X.σ_base n m k h v).symm⟩

/-- Every level of an initial `D`-spectrum is a point. -/
lemma subsingleton_of_isInitial {I : MatrixGroupSpectrum.{u} ℝ G} (hI : IsInitial I) (q : ℕ) :
    Subsingleton (I.X q) :=
  ⟨fun x y => by
    have h := congrArg (fun φ : I ⟶ I => φ.f q) (hI.hom_ext (𝟙 I) (toBase I))
    have hx : x = I.base q := congrFun h x
    have hy : y = I.base q := congrFun h y
    rw [hx, hy]⟩

/-- Degenerate case: a CW `D`-spectrum with no cells is levelwise a point.
Catalogue: ht-def-cw-d-spectrum. -/
theorem CWStructure.subsingleton_of_isEmpty {F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G}
    {adj : ∀ n, F n ⊣ spaceEval n} {X : MatrixGroupSpectrum.{u} ℝ G} (c : CWStructure F adj X)
    (h : ∀ k, IsEmpty (c.attachCells k).ι) (q : ℕ) : Subsingleton (X.X q) := by
  have step : ∀ k : ℤ, IsIso (c.skeleton.map (homOfLE (by omega : k ≤ k + 1))) := by
    intro k
    let a := c.attachCells k
    have : IsIso a.m := ⟨Cofan.IsColimit.desc a.isColimit₂ fun i => (h k).elim i,
      Cofan.IsColimit.hom_ext a.isColimit₁ _ _ fun i => (h k).elim i,
      Cofan.IsColimit.hom_ext a.isColimit₂ _ _ fun i => (h k).elim i⟩
    exact a.isPushout.isIso_inl_of_isIso
  have hconst : ∀ k : ℤ, c.skeleton.IsEventuallyConstantFrom k := by
    intro k j f
    have key : ∀ d : ℕ, ∀ j : ℤ, j = k + d → ∀ g : k ⟶ j, IsIso (c.skeleton.map g) := by
      intro d
      induction d with
      | zero =>
        intro j hj g
        obtain rfl : j = k := by omega
        rw [Subsingleton.elim g (𝟙 _), c.skeleton.map_id]
        infer_instance
      | succ d ih =>
        intro j hj g
        obtain rfl : j = k + d + 1 := by omega
        rw [Subsingleton.elim g (homOfLE (by omega : k ≤ k + d) ≫
          homOfLE (by omega : k + d ≤ k + d + 1)), c.skeleton.map_comp]
        have := ih (k + d) rfl (homOfLE (by omega))
        have := step (k + d)
        infer_instance
    exact key (j - k).toNat j (by have := leOfHom f; omega) f
  obtain ⟨k, hk⟩ := c.trivial_below q
  have := (hconst k).isIso_ι_of_isColimit c.isColimit
  have := hk k le_rfl
  refine ⟨fun x y => ?_⟩
  have e (z : X.X q) : (c.incl.app k).f q ((inv (c.incl.app k)).f q z) = z :=
    congrArg (fun φ : X ⟶ X => φ.f q z) (IsIso.inv_hom_id (c.incl.app k))
  rw [← e x, ← e y, Subsingleton.elim ((inv (c.incl.app k)).f q x)]

section Oracle

/-- The boundary of the `0`-disk is empty. -/
instance : IsEmpty (∂𝔻 0 : TopCat.{u}) :=
  ⟨fun ⟨⟨x, hx⟩⟩ => by simp [Subsingleton.elim x 0] at hx⟩

/-- `F_n(∂𝔻⁰) = F_n(∅)` is initial. -/
noncomputable def isInitialFreeEmpty (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G)
    (adj : ∀ n, F n ⊣ spaceEval n) (n : ℕ) : IsInitial ((F n).obj (∂𝔻 0 : TopCat.{u})) :=
  @IsInitial.ofUnique _ _ _ fun Y => @Equiv.unique _ _
    ⟨⟨TopCat.ofHom ⟨isEmptyElim, continuous_of_discreteTopology⟩⟩,
      fun _ => TopCat.hom_ext (ContinuousMap.ext fun a => isEmptyElim a)⟩ ((adj n).homEquiv _ Y)

/-- `Ψ.map φ` is an isomorphism when `φ` is an endomorphism of `Fin 2`. -/
lemma isIso_mk₁_map (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (n : ℕ) {a b : Fin 2}
    (φ : a ⟶ b) (hab : a = b) :
    IsIso ((ComposableArrows.mk₁ ((F n).map (diskBoundaryInclusion.{u} 0))).map φ) := by
  subst hab
  rw [Subsingleton.elim φ (𝟙 a), CategoryTheory.Functor.map_id]
  infer_instance

/-- Test (`A = S⁰`): `F_n S⁰ = F_n(𝔻⁰)` has a CW structure whose `(-n-1)`-skeleton is trivial and
whose `(-n)`-skeleton is everything: its one cell has dimension `-n`.
Catalogue: ht-def-cw-d-spectrum. -/
theorem exists_cwStructure_free_sphere (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G)
    (adj : ∀ n, F n ⊣ spaceEval n) (n : ℕ) :
    ∃ c : CWStructure F adj ((F n).obj (𝔻 0 : TopCat.{u})),
      IsIso (c.incl.app (-(n : ℤ))) ∧ ∀ q, Subsingleton ((c.skeleton.obj (-(n : ℤ) - 1)).X q) := by
  let Ψ := ComposableArrows.mk₁ ((F n).map (diskBoundaryInclusion.{u} 0))
  let μ : ℤ ⥤ Fin 2 :=
    Monotone.functor (f := fun k : ℤ => if k < -(n : ℤ) then (0 : Fin 2) else 1) fun a b hab => by
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega
  let S : ℤ ⥤ MatrixGroupSpectrum.{u} ℝ G := μ ⋙ Ψ
  have hμ0 : ∀ k : ℤ, k < -(n : ℤ) → μ.obj k = 0 := fun k hk => by
    show (if k < -(n : ℤ) then (0 : Fin 2) else 1) = 0
    exact if_pos hk
  have hμ1 : ∀ k : ℤ, -(n : ℤ) ≤ k → μ.obj k = 1 := fun k hk => by
    show (if k < -(n : ℤ) then (0 : Fin 2) else 1) = 1
    exact if_neg (by omega)
  have hS0 : ∀ k : ℤ, k < -(n : ℤ) → ∀ q, Subsingleton ((S.obj k).X q) := by
    intro k hk q
    show Subsingleton ((Ψ.obj (μ.obj k)).X q)
    rw [hμ0 k hk]
    exact subsingleton_of_isInitial (isInitialFreeEmpty F adj n) q
  let ι : S ⟶ (Functor.const ℤ).obj ((F n).obj (𝔻 0)) :=
    { app := fun k => Ψ.map (homOfLE (Fin.le_last _))
      naturality := fun i j f => by
        show Ψ.map (μ.map f) ≫ Ψ.map _ = Ψ.map _ ≫ 𝟙 _
        rw [Category.comp_id, ← Ψ.map_comp]
        exact congrArg Ψ.map (Subsingleton.elim _ _) }
  have hι : IsIso (ι.app (-(n : ℤ))) :=
    isIso_mk₁_map F n (homOfLE (Fin.le_last _) : μ.obj (-(n : ℤ)) ⟶ Fin.last 1) (hμ1 _ le_rfl)
  have hconst : S.IsEventuallyConstantFrom (-(n : ℤ)) := fun j f =>
    isIso_mk₁_map F n (μ.map f) ((hμ1 _ le_rfl).trans (hμ1 j (leOfHom f)).symm)
  have hattach : ∀ k : ℤ, Nonempty (AttachCells.{u} (cellsOfDim F (k + 1))
      (S.map (homOfLE (by omega : k ≤ k + 1)))) := by
    intro k
    by_cases hk : k + 1 = -(n : ℤ)
    · refine (nonempty_attachCells_iff _ _).2 (MorphismProperty.le_pushouts _ _
        (MorphismProperty.le_coproducts _ _ ?_))
      have key : ∀ (a b : Fin 2) (φ : a ⟶ b), a = 0 → b = 1 →
          MorphismProperty.ofHoms (cellsOfDim F (k + 1)) (Ψ.map φ) := by
        rintro a b φ rfl rfl
        exact MorphismProperty.ofHoms.mk (f := cellsOfDim F (k + 1)) ⟨(n, 0), by
          simp only [cellDim]; omega⟩
      exact key (μ.obj k) (μ.obj (k + 1)) (μ.map (homOfLE (by omega))) (hμ0 k (by omega))
        (hμ1 (k + 1) (by omega))
    · have hiso : IsIso (S.map (homOfLE (by omega : k ≤ k + 1))) :=
        isIso_mk₁_map F n (μ.map (homOfLE (by omega : k ≤ k + 1))) (by
          by_cases h : k + 1 < -(n : ℤ)
          · rw [hμ0 k (by omega), hμ0 (k + 1) h]
          · rw [hμ1 k (by omega), hμ1 (k + 1) (by omega)])
      let I := (F n).obj (∂𝔻 0 : TopCat.{u})
      let hI := isInitialFreeEmpty F adj n
      exact ⟨{
        ι := PEmpty
        π := isEmptyElim
        cofan₁ := Cofan.mk I (fun i => isEmptyElim i)
        cofan₂ := Cofan.mk I (fun i => isEmptyElim i)
        isColimit₁ := Cofan.IsColimit.mk _ (fun t => hI.to t.pt) (fun _ i => isEmptyElim i)
          (fun _ _ _ => hI.hom_ext _ _)
        isColimit₂ := Cofan.IsColimit.mk _ (fun t => hI.to t.pt) (fun _ i => isEmptyElim i)
          (fun _ _ _ => hI.hom_ext _ _)
        m := 𝟙 I
        hm := fun i => isEmptyElim i
        g₁ := hI.to _
        g₂ := hI.to _
        isPushout := IsPushout.of_vert_isIso ⟨hI.hom_ext _ _⟩ }⟩
  have : IsIso ((Cocone.mk _ ι).ι.app (-(n : ℤ))) := hι
  refine ⟨{
      skeleton := S
      incl := ι
      isColimit := hconst.isColimitOfIsIso (Cocone.mk _ ι)
      attachCells := fun k => (hattach k).some
      trivial_below := fun q => ⟨-(n : ℤ) - 1, fun k' hk' => hS0 k' (by omega) q⟩ }, hι,
    fun q => hS0 _ (by omega) q⟩

end Oracle

end MatrixGroupSpectrum

noncomputable section

namespace MatrixGroupSpectrum.SphereCWPrep

open Topology OnePoint

/-- A map `X⁺ × Y⁺ → Z⁺` extending a continuous `f`, with `∞` absorbing, is continuous
once `f`-preimages of compact sets lie in products of closed compact sets. -/
theorem continuous_onePoint_prod {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {F : OnePoint X × OnePoint Y → OnePoint Z}
    {f : X × Y → Z} (hf : Continuous f)
    (hF : ∀ (x : X) (y : Y), F ((x : OnePoint X), (y : OnePoint Y)) = f (x, y))
    (hF₁ : ∀ y, F (∞, y) = ∞) (hF₂ : ∀ x, F (x, ∞) = ∞)
    (hK : ∀ K : Set Z, IsCompact K → ∃ K₁ : Set X, ∃ K₂ : Set Y,
      IsClosed K₁ ∧ IsCompact K₁ ∧ IsClosed K₂ ∧ IsCompact K₂ ∧
        ∀ x y, f (x, y) ∈ K → x ∈ K₁ ∧ y ∈ K₂) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  induction a using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, hF₁, hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨K₁, K₂, hK₁c, hK₁k, -, -, hK⟩ := hK s hs
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hasBasis_nhds_infty.mem_of_mem ⟨hK₁c, hK₁k⟩)]
    rintro ⟨a', b'⟩ ha
    induction a' using OnePoint.rec with
    | infty => exact Or.inr (hF₁ b')
    | coe x =>
      induction b' using OnePoint.rec with
      | infty => exact Or.inr (hF₂ _)
      | coe y =>
        refine Or.inl ⟨f (x, y), fun h => ?_, (hF x y).symm⟩
        rcases ha with ⟨x', hx', hxx⟩ | ha
        · exact hx' (by rw [OnePoint.coe_injective hxx]; exact (hK x y h).1)
        · exact OnePoint.coe_ne_infty x ha
  | coe x =>
    induction b using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF₂, hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K₁, K₂, -, -, hK₂c, hK₂k, hK⟩ := hK s hs
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hasBasis_nhds_infty.mem_of_mem ⟨hK₂c, hK₂k⟩)]
      rintro ⟨a', b'⟩ hb
      induction a' using OnePoint.rec with
      | infty => exact Or.inr (hF₁ b')
      | coe x' =>
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ _)
        | coe y =>
          refine Or.inl ⟨f (x', y), fun h => ?_, (hF x' y).symm⟩
          rcases hb with ⟨y', hy', hyy⟩ | hb
          · exact hy' (by rw [OnePoint.coe_injective hyy]; exact (hK x' y h).2)
          · exact OnePoint.coe_ne_infty y hb
    | coe y =>
      have he : IsOpenEmbedding (Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y)) :=
        isOpenEmbedding_coe.prodMap isOpenEmbedding_coe
      have hc : ContinuousAt (F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y))
          (x, y) := by
        have : F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y) =
            ((↑) : Z → OnePoint Z) ∘ f := funext fun p => hF p.1 p.2
        rw [this]
        exact (continuous_coe.comp hf).continuousAt
      exact (he.continuousAt_iff (x := (x, y))).1 hc

/-- Concatenation `Sʲ ∧ Sᵐ → Sˡ` (`j + m = l`), `(v, w) ↦ (v, w)`, `Sʲ = (ℝʲ)⁺`. -/
def cat (j m l : ℕ) (h : j + m = l) :
    OnePoint (Fin j → ℝ) → OnePoint (Fin m → ℝ) → OnePoint (Fin l → ℝ)
  | OnePoint.some v, OnePoint.some w => OnePoint.some (Fin.append v w ∘ Fin.cast h.symm)
  | _, _ => ∞

/-- Concatenation of spheres is jointly continuous. -/
theorem continuous_cat (j m l : ℕ) (h : j + m = l) :
    Continuous fun p : OnePoint (Fin j → ℝ) × OnePoint (Fin m → ℝ) => cat j m l h p.1 p.2 := by
  refine continuous_onePoint_prod
    (f := fun p : (Fin j → ℝ) × (Fin m → ℝ) => Fin.append p.1 p.2 ∘ Fin.cast h.symm) ?_
    (fun _ _ => rfl) (fun y => by cases y <;> rfl) (fun x => by cases x <;> rfl) fun K hK => ?_
  · exact continuous_pi fun i => (continuous_apply _).comp (Fin.continuous_append j m)
  · have c₁ : Continuous fun y : Fin l → ℝ => fun i : Fin j => y (Fin.cast h (Fin.castAdd m i)) :=
      continuous_pi fun i => continuous_apply _
    have c₂ : Continuous fun y : Fin l → ℝ => fun i : Fin m => y (Fin.cast h (Fin.natAdd j i)) :=
      continuous_pi fun i => continuous_apply _
    refine ⟨_, _, (hK.image c₁).isClosed, hK.image c₁, (hK.image c₂).isClosed, hK.image c₂,
      fun x z hxz => ⟨⟨_, hxz, ?_⟩, ⟨_, hxz, ?_⟩⟩⟩
    · ext i
      simp
    · ext i
      simp

/-- Concatenation is associative. -/
theorem append_cast_assoc {j m p l₁ l₂ : ℕ} (e₁ : l₁ = j + m) (e₂ : l₂ = l₁ + p)
    (e₃ : l₂ = j + (m + p)) (v : Fin j → ℝ) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    Fin.append (Fin.append v a ∘ Fin.cast e₁) b ∘ Fin.cast e₂ =
      Fin.append v (Fin.append a b) ∘ Fin.cast e₃ := by
  subst e₁ e₂
  funext i
  simp [Fin.append_assoc]

/-- Concatenating with the empty vector on the left does nothing. -/
theorem append_nil_cast {j m : ℕ} (hj : j = 0) (e : m = j + m) (z : Fin j → ℝ)
    (v : Fin m → ℝ) : Fin.append z v ∘ Fin.cast e = v := by
  subst hj
  funext i
  rw [Function.comp_apply, Fin.append_left_nil z v rfl, Function.comp_apply]
  exact congrArg v (Fin.ext (by simp))

/-- Concatenating with the empty vector on the right does nothing. -/
theorem append_cast_nil {j : ℕ} (e : j = j + 0) (v : Fin j → ℝ) (z : Fin 0 → ℝ) :
    Fin.append v z ∘ Fin.cast e = v := by
  funext i
  rw [Function.comp_apply, Fin.append_right_nil v z rfl, Function.comp_apply]
  exact congrArg v (Fin.ext (by simp))

/-- The structure maps of a `D`-spectrum see the sphere coordinate only up to `Fin.cast`. -/
theorem σ_cast {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}
    (X : MatrixGroupSpectrum.{u} ℝ G) {n j j' k : ℕ} (e : j = j') (h : n + j = k)
    (h' : n + j' = k) (x : X.X n) (z : Fin j' → ℝ) :
    X.σ n j k h x (OnePoint.some (z ∘ Fin.cast e)) = X.σ n j' k h' x (OnePoint.some z) := by
  subst e
  rfl

/-- `σ(x, 0) = x` for the empty sphere coordinate. -/
theorem σ_nil {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}
    (X : MatrixGroupSpectrum.{u} ℝ G) {n j : ℕ} (hj : j = 0) (h : n + j = n) (x : X.X n)
    (z : Fin j → ℝ) : X.σ n j n h x (OnePoint.some z) = x := by
  subst hj
  rw [Subsingleton.elim z 0]
  exact X.σ_zero n x

/-- Two maps of `D`-spectra with the same levels are equal. -/
theorem hom_ext {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}
    {X Y : MatrixGroupSpectrum.{u} ℝ G} {φ ψ : X ⟶ Y} (h : ∀ q, φ.f q = ψ.f q) : φ = ψ := by
  obtain ⟨f, _, _, _, _⟩ := φ
  obtain ⟨g, _, _, _, _⟩ := ψ
  obtain rfl : f = g := funext h
  rfl

variable (A : Type u) [TopologicalSpace A] (n : ℕ)

/-- The underlying set of `A₊ ∧ S^{q-n}` (a point for `q < n`), `none` the basepoint. -/
def Lev (q : ℕ) : Type u :=
  Option {_p : A × (Fin (q - n) → ℝ) // n ≤ q}

/-- The quotient map `(A × (ℝ^{q-n})⁺) ⊔ ∗ → A₊ ∧ S^{q-n}`. -/
def proj (q : ℕ) : (A × OnePoint (Fin (q - n) → ℝ)) ⊕ PUnit.{u + 1} → Lev A n q
  | Sum.inl (a, OnePoint.some v) => if h : n ≤ q then Option.some ⟨(a, v), h⟩ else none
  | _ => none

/-- `A₊ ∧ S^{q-n}` carries the quotient topology. -/
instance (q : ℕ) : TopologicalSpace (Lev A n q) :=
  TopologicalSpace.coinduced (proj A n q) inferInstance

/-- `proj` is a quotient map. -/
theorem isQuotientMap_proj (q : ℕ) : IsQuotientMap (proj A n q) where
  eq_coinduced := rfl
  surjective
    | none => ⟨Sum.inr PUnit.unit, rfl⟩
    | Option.some ⟨(a, v), h⟩ => ⟨Sum.inl (a, OnePoint.some v), dif_pos h⟩

variable {A n}

omit [TopologicalSpace A] in
/-- `proj` on a point of `A × ℝ^{q-n}`. -/
theorem proj_some {q : ℕ} (hq : n ≤ q) (a : A) (v : Fin (q - n) → ℝ) :
    proj A n q (Sum.inl (a, OnePoint.some v)) = Option.some ⟨(a, v), hq⟩ :=
  dif_pos hq

omit [TopologicalSpace A] in
/-- Below level `n` the free prespectrum is a point. -/
theorem lev_eq_none {q : ℕ} (hq : ¬ n ≤ q) (x : Lev A n q) : x = none := by
  rcases x with _ | ⟨_, h⟩
  · rfl
  · exact absurd h hq

/-- The structure maps `(A₊ ∧ S^{q-n}) ∧ Sᵐ → A₊ ∧ S^{k-n}`. -/
def levσ (q m k : ℕ) (h : q + m = k) : Lev A n q → OnePoint (Fin m → ℝ) → Lev A n k
  | Option.some ⟨(a, v), hq⟩, OnePoint.some w =>
    Option.some ⟨(a, Fin.append v w ∘ Fin.cast (by omega : k - n = q - n + m)), by omega⟩
  | _, _ => none

/-- `levσ` on representatives. -/
def preσ (q m k : ℕ) (h : q + m = k) :
    (A × OnePoint (Fin (q - n) → ℝ)) × OnePoint (Fin m → ℝ) →
      (A × OnePoint (Fin (k - n) → ℝ)) ⊕ PUnit.{u + 1} :=
  fun p => if hq : n ≤ q then Sum.inl (p.1.1, cat (q - n) m (k - n) (by omega) p.1.2 p.2)
    else Sum.inr PUnit.unit

/-- `preσ` is continuous. -/
theorem continuous_preσ (q m k : ℕ) (h : q + m = k) :
    Continuous (preσ (A := A) (n := n) q m k h) := by
  unfold preσ
  split_ifs with hq
  · exact continuous_inl.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_cat (q - n) m (k - n) (by omega)).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  · exact continuous_const

omit [TopologicalSpace A] in
/-- `levσ` is induced by `preσ`. -/
theorem levσ_proj (q m k : ℕ) (h : q + m = k) (p : A × OnePoint (Fin (q - n) → ℝ))
    (w : OnePoint (Fin m → ℝ)) :
    levσ q m k h (proj A n q (Sum.inl p)) w = proj A n k (preσ q m k h (p, w)) := by
  obtain ⟨a, x⟩ := p
  by_cases hq : n ≤ q
  · have hp : preσ q m k h ((a, x), w) =
        Sum.inl (a, cat (q - n) m (k - n) (by omega) x w) := dif_pos hq
    rw [hp]
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v =>
      rw [proj_some hq]
      induction w using OnePoint.rec with
      | infty => rfl
      | coe w => exact (proj_some (by omega) a _).symm
  · have hp : preσ q m k h ((a, x), w) = Sum.inr PUnit.unit := dif_neg hq
    rw [lev_eq_none hq (proj A n q _), hp]
    rfl

/-- The structure maps of `F_n(A₊)` are continuous. -/
theorem continuous_levσ (q m k : ℕ) (h : q + m = k) :
    Continuous fun p : Lev A n q × OnePoint (Fin m → ℝ) => levσ q m k h p.1 p.2 := by
  refine (isQuotientMap_proj A n q).continuous_lift_prod_left ?_
  have he : (fun p : ((A × OnePoint (Fin (q - n) → ℝ)) ⊕ PUnit.{u + 1}) × OnePoint (Fin m → ℝ) =>
      levσ q m k h (proj A n q p.1) p.2) =
      Sum.elim (fun p => proj A n k (preσ q m k h p)) (fun _ => none) ∘
        Homeomorph.sumProdDistrib := by
    funext ⟨p, w⟩
    rcases p with p | _
    · exact levσ_proj q m k h p w
    · rfl
  rw [he]
  exact (((isQuotientMap_proj A n k).continuous.comp (continuous_preσ q m k h)).sumElim
    continuous_const).comp Homeomorph.sumProdDistrib.continuous

variable (A n) in
/-- The free prespectrum `F_n(A₊)` (`D = N`): level `q` is `A₊ ∧ S^{q-n}` (a point for `q < n`),
`σ((a, v), w) = (a, (v, w))`. -/
def freeObj : MatrixGroupSpectrum.{u} ℝ natGroup where
  X q := Lev A n q
  base _ := none
  act _ _ x := x
  σ := levσ
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ q m k h := continuous_levσ q m k h
  σ_base _ _ _ _ v := by cases v <;> rfl
  σ_infty _ _ _ _ x := by rcases x with _ | ⟨⟨a, v⟩, hq⟩ <;> rfl
  σ_zero q x := by
    rcases x with _ | ⟨⟨a, v⟩, hq⟩
    · rfl
    · exact congrArg Option.some (Subtype.ext (Prod.ext rfl (append_cast_nil _ v _)))
  σ_assoc q m p k l h₁ h₂ x a b := by
    rcases x with _ | ⟨⟨c, v⟩, hq⟩
    · rfl
    · exact congrArg Option.some (Subtype.ext (Prod.ext rfl
        (append_cast_assoc (j := q - n) (l₁ := k - n) (l₂ := l - n) _ _ _ v a b)))
  σ_equivariant q m k h B₁ B C hC x v := by
    have hB : (B : Matrix (Fin m) (Fin m) ℝ) = 1 := Submonoid.mem_bot.1 B.2
    rw [hB]
    induction v using OnePoint.rec with
    | infty => rfl
    | coe v => simp [Matrix.one_mulVec]

/-- `F_n` on maps, `(a, v) ↦ (f a, v)`. -/
def freeMapLev {B : Type u} (f : A → B) (q : ℕ) : Lev A n q → Lev B n q :=
  Option.map fun p => ⟨(f p.1.1, p.1.2), p.2⟩

/-- `F_n` of a continuous map is continuous levelwise. -/
theorem continuous_freeMapLev {B : Type u} [TopologicalSpace B] {f : A → B} (hf : Continuous f)
    (q : ℕ) : Continuous (freeMapLev (n := n) f q) := by
  refine (isQuotientMap_proj A n q).continuous_iff.2 ?_
  have he : freeMapLev (n := n) f q ∘ proj A n q =
      proj B n q ∘ Sum.map (Prod.map f id) id := by
    funext p
    rcases p with ⟨a, x⟩ | _
    · by_cases hq : n ≤ q
      · induction x using OnePoint.rec with
        | infty => rfl
        | coe v =>
          simp only [Function.comp_apply, Sum.map_inl, Prod.map, id, proj_some hq]
          rfl
      · exact (lev_eq_none hq _).trans (lev_eq_none hq _).symm
    · rfl
  rw [he]
  exact (isQuotientMap_proj B n q).continuous.comp ((hf.prodMap continuous_id).sumMap
    continuous_id)

/-- `F_n` on a continuous map. -/
def freeMap {B : Type u} [TopologicalSpace B] (f : C(A, B)) : freeObj A n ⟶ freeObj B n :=
  ⟨fun q => freeMapLev f q, fun q => continuous_freeMapLev f.continuous q, fun _ => rfl,
    fun _ _ _ => rfl, fun q m k h x v => by
      rcases x with _ | ⟨⟨a, u⟩, hq⟩
      · rfl
      · cases v <;> rfl⟩

variable (n) in
/-- The free prespectrum functor `F_n : Top → N^S`, `A ↦ F_n(A₊)`. -/
def freePrespectrum : TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ natGroup where
  obj A := freeObj A n
  map f := freeMap f.hom
  map_id _ := hom_ext fun q => funext fun x => by rcases x with _ | ⟨⟨a, v⟩, hq⟩ <;> rfl
  map_comp _ _ := hom_ext fun q => funext fun x => by rcases x with _ | ⟨⟨a, v⟩, hq⟩ <;> rfl

/-- The extension `(a, v) ↦ σ(g a, v)` of a map `g : A → Xₙ`. -/
def extLev (X : MatrixGroupSpectrum.{u} ℝ natGroup) (g : A → X.X n) (q : ℕ) : Lev A n q → X.X q
  | none => X.base q
  | Option.some ⟨(a, v), hq⟩ => X.σ n (q - n) q (by omega) (g a) (OnePoint.some v)

/-- The extension of a continuous map is continuous levelwise. -/
theorem continuous_extLev (X : MatrixGroupSpectrum.{u} ℝ natGroup) {g : A → X.X n}
    (hg : Continuous g) (q : ℕ) : Continuous (extLev X g q) := by
  refine (isQuotientMap_proj A n q).continuous_iff.2 ?_
  by_cases hq : n ≤ q
  · have he : extLev X g q ∘ proj A n q = Sum.elim
        (fun p => X.σ n (q - n) q (by omega) (g p.1) p.2) (fun _ => X.base q) := by
      funext p
      rcases p with ⟨a, x⟩ | _
      · induction x using OnePoint.rec with
        | infty => exact (X.σ_infty _ _ _ _ _).symm
        | coe v =>
          simp only [Function.comp_apply, proj_some hq]
          rfl
      · rfl
    rw [he]
    exact ((X.continuous_σ _ _ _ _).comp
      ((hg.comp continuous_fst).prodMk continuous_snd)).sumElim continuous_const
  · have he : extLev X g q ∘ proj A n q = fun _ => X.base q := by
      funext p
      simp only [Function.comp_apply, lev_eq_none hq (proj A n q p)]
      rfl
    rw [he]
    exact continuous_const

/-- The prespectrum map `F_n(A₊) → X` adjoint to `g : A → Xₙ`. -/
def extHom (X : MatrixGroupSpectrum.{u} ℝ natGroup) {g : A → X.X n} (hg : Continuous g) :
    freeObj A n ⟶ X :=
  ⟨extLev X g, continuous_extLev X hg, fun _ => rfl, fun q B x => by
      have hB : B = 1 := Subtype.ext (Submonoid.mem_bot.1 B.2)
      rw [hB, X.act_one]
      rfl,
    fun q m k h x v => by
      rcases x with _ | ⟨⟨a, u⟩, hq⟩
      · exact (X.σ_base _ _ _ _ _).symm
      · induction v using OnePoint.rec with
        | infty => exact (X.σ_infty _ _ _ _ _).symm
        | coe w =>
          change X.σ n (k - n) k _ (g a) (OnePoint.some (Fin.append u w ∘ Fin.cast _)) =
            X.σ q m k h (X.σ n (q - n) q _ (g a) (OnePoint.some u)) (OnePoint.some w)
          rw [X.σ_assoc]
          exact σ_cast X _ _ _ (g a) (Fin.append u w)⟩

variable (A n) in
/-- The unit `A → (F_n(A₊))ₙ`, `a ↦ (a, 0)`. -/
def unitLev (a : A) : Lev A n n :=
  Option.some ⟨(a, 0), le_rfl⟩

/-- The unit is continuous. -/
theorem continuous_unitLev : Continuous (unitLev A n) := by
  have he : unitLev A n = proj A n n ∘ fun a => Sum.inl (a, OnePoint.some 0) :=
    funext fun a => (proj_some le_rfl a 0).symm
  rw [he]
  exact (isQuotientMap_proj A n n).continuous.comp
    (continuous_inl.comp (continuous_id.prodMk continuous_const))

variable (n) in
/-- The free–forgetful adjunction `F_n ⊣ Evₙ` for prespectra: maps `F_n(A₊) → X` are maps
`A → Xₙ`. -/
def freePrespectrumAdj : freePrespectrum.{u} n ⊣ spaceEval n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X =>
        { toFun := fun φ => TopCat.ofHom ⟨fun a => φ.f n (unitLev A n a),
            (φ.continuous_f n).comp continuous_unitLev⟩
          invFun := fun g => extHom X g.hom.continuous
          left_inv := fun φ => hom_ext fun q => funext fun x => by
            rcases x with _ | ⟨⟨a, v⟩, hq⟩
            · exact (φ.f_base q).symm
            · refine (φ.f_σ n (q - n) q (by omega) (unitLev A n a)
                (OnePoint.some v)).symm.trans ?_
              exact congrArg (φ.f q) (congrArg Option.some (Subtype.ext (Prod.ext rfl
                (append_nil_cast (Nat.sub_self n) _ _ v))))
          right_inv := fun g => TopCat.ext fun a => σ_nil X (Nat.sub_self n) _ (g a) 0 }
      homEquiv_naturality_left_symm := fun f g => hom_ext fun q => funext fun x => by
        rcases x with _ | ⟨⟨a, v⟩, hq⟩ <;> rfl
      homEquiv_naturality_right := fun f g => TopCat.ext fun a => rfl }

/-- Inhabitant: the CW structure of the sphere prespectrum `S = F_0 S⁰ = F_0(𝔻⁰)` (`D = N`,
`F_n` the free prespectrum functors): one cell `F_0 D⁰₊` in dimension `0`, attached along
`F_0(∂𝔻⁰) = ∗` — the source's example `F_n A` (`A` a finite based CW complex) at `n = 0`,
`A = S⁰`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered
(opening paragraph, pdf p. 34); the example `F_n A` is the one used in the proof of Lemma 11.3.
Catalogue: ht-def-cw-d-spectrum. -/
def sphereCW_prepWitness :
    CWStructure (fun n => freePrespectrum.{0} n) (fun n => freePrespectrumAdj n)
      ((freePrespectrum.{0} 0).obj (𝔻 0)) :=
  (exists_cwStructure_free_sphere _ _ 0).choose

/-- The sphere prespectrum `F_0 S⁰` carrying `sphereCW_prepWitness` is not levelwise a point:
level `q` is `S⁰ ∧ S^q = S^q`.
Catalogue: ht-def-cw-d-spectrum. -/
theorem sphere_level_nontrivial (q : ℕ) :
    Nontrivial (((freePrespectrum.{0} 0).obj (𝔻 0)).X q) :=
  ⟨Option.some ⟨(ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩, 0), Nat.zero_le q⟩, none,
    Option.some_ne_none _⟩

end MatrixGroupSpectrum.SphereCWPrep

end

