import Canon.Lemmas.ComplementaryLemmas.SpectralCurve.Root
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Spectral curves

The spectral curve of sections `a₁, …, aᵣ` of the powers `D, …, D ^ r` of a line bundle `D` lies in
the total space of `D` and has the equation `t ^ r - a₁ t ^ (r - 1) + ⋯ + (-1) ^ r aᵣ = 0`.

Where `D` has a generator `e`, the sections are `aᵢ = αᵢ e ^ i` for functions `αᵢ`, a point of the
total space is a multiple `t e`, and the curve is `Spec` of the functions with a root of
`t ^ r - α₁ t ^ (r - 1) + ⋯ + (-1) ^ r αᵣ` adjoined. A change of generator scales the root.

## Main definitions

* `AlgebraicGeometry.spectralCurve`: the spectral curve.
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial AlgebraicGeometry Scheme.Modules TopologicalSpace

namespace ComplementaryLemmas.SpectralCurve

variable {Y : Scheme.{u}} {D : Y.Modules}

/-- The function `f` with `s = f e`, for a generator `e`. -/
def coord {U : Y.Opens} {e : Γ(D, U)} (he : IsGenerator D e) (s : Γ(D, U)) : Γ(Y, U) :=
  ((he U le_rfl).2 s).choose

theorem coord_smul {U : Y.Opens} {e : Γ(D, U)} (he : IsGenerator D e) (s : Γ(D, U)) :
    coord he s • e = s :=
  (congrArg (coord he s • ·) (res_self e)).symm.trans ((he U le_rfl).2 s).choose_spec

theorem coord_eq {U : Y.Opens} {e : Γ(D, U)} (he : IsGenerator D e) {s : Γ(D, U)} {f : Γ(Y, U)}
    (h : f • e = s) : coord he s = f :=
  (he U le_rfl).1 (by simpa only [res_self, h] using coord_smul he s)

variable (D) in
/-- An affine open with a generator of `D` on it. -/
structure Chart where
  /-- The affine open. -/
  opens : Y.Opens
  isAffineOpen : IsAffineOpen opens
  /-- The generator. -/
  gen : Γ(D, opens)
  isGenerator : IsGenerator D gen

/-- Charts are ordered by their opens. -/
instance : Preorder (Chart D) := Preorder.lift Chart.opens

variable {r : ℕ} (a : ∀ i : Fin r, Γ(tensorPower D (i + 1), ⊤))

namespace Chart

/-- The functions `αᵢ` with `aᵢ = αᵢ e ^ i` on a chart. -/
def coeff (c : Chart D) (i : Fin r) : Γ(Y, c.opens) :=
  coord (c.isGenerator.powSection (i + 1)) ((tensorPower D (i + 1)).res le_top (a i))

/-- The equation `t ^ r - α₁ t ^ (r - 1) + ⋯ + (-1) ^ r αᵣ` on a chart. -/
def equation (c : Chart D) : Γ(Y, c.opens)[X] :=
  (spectralPolynomial r Γ(Y, c.opens)).map (MvPolynomial.eval (c.coeff a))

variable {c c' c'' : Chart D}

/-- The function `h` with `e = h e'` for the generators on a smaller and a larger chart. -/
def ratio (h : c ≤ c') : Γ(Y, c.opens) :=
  coord (c'.isGenerator.res h) c.gen

theorem ratio_smul (h : c ≤ c') : ratio h • D.res h c'.gen = c.gen :=
  coord_smul _ _

theorem isUnit_ratio (h : c ≤ c') : IsUnit (ratio h) := by
  refine IsUnit.of_mul_eq_one (coord c.isGenerator (D.res h c'.gen)) ?_
  refine (c.isGenerator c.opens le_rfl).1 ?_
  simp only [res_self]
  rw [mul_smul, coord_smul, ratio_smul, one_smul]

theorem ratio_self (h : c ≤ c) : ratio h = 1 :=
  coord_eq _ (by rw [one_smul, res_self])

theorem ratio_trans (h : c ≤ c') (h' : c' ≤ c'') :
    ratio (h.trans h') = Y.presheaf.map (homOfLE h).op (ratio h') * ratio h := by
  refine coord_eq _ ?_
  have h1 : D.res h (ratio h' • D.res h' c''.gen) = D.res h c'.gen :=
    congrArg _ (ratio_smul h')
  rw [res_smul, res_res] at h1
  rw [mul_comm, mul_smul]
  exact (congrArg (ratio h • ·) h1).trans (ratio_smul h)

theorem coeff_res (h : c ≤ c') (i : Fin r) :
    Y.presheaf.map (homOfLE h).op (c'.coeff a i) = ratio h ^ (i.1 + 1) * c.coeff a i := by
  have h1 : c'.coeff a i • powSection c'.gen (i.1 + 1) =
      (tensorPower D (i + 1)).res le_top (a i) := coord_smul _ _
  have h2 : c.coeff a i • powSection c.gen (i.1 + 1) =
      (tensorPower D (i + 1)).res le_top (a i) := coord_smul _ _
  have h3 := congrArg ((tensorPower D (i + 1)).res (show c.opens ≤ c'.opens from h)) h1
  rw [res_smul, res_res, res_powSection] at h3
  rw [← ratio_smul h, powSection_smul, smul_smul] at h2
  refine ((c'.isGenerator.res h).powSection (i.1 + 1) c.opens le_rfl).1 ?_
  simp only [res_self]
  rw [mul_comm]
  exact h3.trans h2.symm

theorem equation_map (h : c ≤ c') :
    (c'.equation a).map (Y.presheaf.map (homOfLE h).op).hom =
      (c.equation a).scaleRoots (ratio h) := by
  rw [equation, equation, map_eval_map, map_eval_scaleRoots]
  exact congrArg (fun α => (spectralPolynomial r _).map (MvPolynomial.eval α))
    (funext fun i => coeff_res a h i)

/-- The curve over a chart: `Spec` of the functions with a root of the equation adjoined. -/
def curve (c : Chart D) : Scheme.{u} := Spec (.of (AdjoinRoot (c.equation a)))

/-- The projection of the curve to a chart. -/
def proj (c : Chart D) : c.curve a ⟶ Spec Γ(Y, c.opens) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of _))

/-- The inclusion of the curve over a smaller chart in that over a larger one. The point `t e` of
the total space is `t h e'`. -/
def map (h : c ≤ c') : c.curve a ⟶ c'.curve a :=
  Spec.map (CommRingCat.ofHom (rootHom _ (equation_map a h)))

theorem isPullback_map (h : c ≤ c') :
    IsPullback (map a h) (c.proj a) (c'.proj a) (Spec.map (Y.presheaf.map (homOfLE h).op)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_rootHom _ (equation_map a h) (isUnit_ratio h))).flip

theorem map_self (h : c ≤ c) : map a h = 𝟙 _ := by
  refine (congrArg Spec.map (CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_))).trans
    (Spec.map_id _)
  · refine (rootHom_comp_of _ (equation_map a h)).trans ?_
    ext x
    exact congrArg (AdjoinRoot.of (c.equation a))
      (ConcreteCategory.congr_hom (Y.presheaf.map_id _) x)
  · refine (rootHom_root _ (equation_map a h)).trans ?_
    rw [ratio_self, map_one, one_mul]
    rfl

theorem map_trans (h : c ≤ c') (h' : c' ≤ c'') : map a (h.trans h') = map a h ≫ map a h' := by
  refine (congrArg Spec.map (CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_))).trans
    (Spec.map_comp _ _)
  · refine (rootHom_comp_of _ (equation_map a (h.trans h'))).trans ?_
    change _ = ((rootHom _ (equation_map a h)).comp (rootHom _ (equation_map a h'))).comp _
    rw [RingHom.comp_assoc, rootHom_comp_of, ← RingHom.comp_assoc, rootHom_comp_of,
      RingHom.comp_assoc]
    congr 1
    ext x
    have h1 : c.opens ≤ c'.opens := h
    have h2 : c'.opens ≤ c''.opens := h'
    exact ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE h2).op (homOfLE h1).op) x
  · refine (rootHom_root _ (equation_map a (h.trans h'))).trans ?_
    change _ = rootHom _ (equation_map a h) (rootHom _ (equation_map a h') (AdjoinRoot.root _))
    rw [rootHom_root, map_mul, rootHom_root, ← mul_assoc, ratio_trans, map_mul]
    congr 2
    exact (RingHom.congr_fun (rootHom_comp_of _ (equation_map a h)) _).symm

end Chart

theorem isBasis_chart (hD : D.IsInvertible) :
    Opens.IsBasis (Set.range fun c : Chart D => c.isAffineOpen.fromSpec.opensRange) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨V, hV, e, he⟩ := hD.exists_isGenerator x
  obtain ⟨W, hW, hxW, h⟩ := Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens
    (show x ∈ U ⊓ V from ⟨hx, hV⟩)
  exact ⟨W, ⟨⟨W, hW, _, he.res (h.trans inf_le_right)⟩, IsAffineOpen.opensRange_fromSpec hW⟩, hxW,
    h.trans inf_le_left⟩

/-- The charts as an open cover. -/
def cover (hD : D.IsInvertible) : Y.OpenCover where
  I₀ := Chart D
  X c := Spec Γ(Y, c.opens)
  f c := c.isAffineOpen.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨_, ⟨c, rfl⟩, hx, -⟩ := Opens.isBasis_iff_nbhd.1 (isBasis_chart hD) (Opens.mem_top x)
    exact ⟨c, hx⟩

instance (hD : D.IsInvertible) : Preorder (cover hD).I₀ := inferInstanceAs (Preorder (Chart D))

instance (hD : D.IsInvertible) : (cover hD).LocallyDirected :=
  .ofIsBasisOpensRange (fun {c c'} => by
    change c.opens ≤ c'.opens ↔
      c.isAffineOpen.fromSpec.opensRange ≤ c'.isAffineOpen.fromSpec.opensRange
    rw [c.isAffineOpen.opensRange_fromSpec, c'.isAffineOpen.opensRange_fromSpec]) (isBasis_chart hD)

theorem cover_trans (hD : D.IsInvertible) {c c' : Chart D} (h : c ≤ c') :
    (cover hD).trans (homOfLE h) = Spec.map (Y.presheaf.map (homOfLE h).op) :=
  (cancel_mono c'.isAffineOpen.fromSpec).1 <| ((cover hD).trans_map (homOfLE h)).trans
    (IsAffineOpen.map_fromSpec _ c.isAffineOpen (homOfLE h).op).symm

/-- The curves over the charts, to be glued along the changes of generator. -/
def gluingData (hD : D.IsInvertible) : (cover hD).RelativeGluingData where
  functor :=
    { obj c := Chart.curve a c
      map f := Chart.map a (leOfHom f)
      map_id _ := Chart.map_self a le_rfl
      map_comp f g := Chart.map_trans a (leOfHom f) (leOfHom g) }
  natTrans :=
    { app c := Chart.proj a c
      naturality _ _ f := (Chart.isPullback_map a (leOfHom f)).w.trans
        (congrArg (Chart.proj a _ ≫ ·) (cover_trans hD (leOfHom f)).symm) }
  equifibered c c' f :=
    (congrArg (IsPullback (Chart.map a (leOfHom f)) (Chart.proj a c) (Chart.proj a c'))
      (cover_trans hD (leOfHom f)).symm).mp (Chart.isPullback_map a (leOfHom f))

end ComplementaryLemmas.SpectralCurve

namespace AlgebraicGeometry

/-- The spectral curve `Y_a → Y` of `a = (a₁, …, aᵣ)`, `aᵢ ∈ Γ(Y, D ^ i)`, for a line bundle `D`
on `Y`: the subscheme of the total space of `D` with equation
`t ^ r - a₁ t ^ (r - 1) + ⋯ + (-1) ^ r aᵣ = 0`. For a `T`-point `a` of the Hitchin base of `GL_r`
and `D` on `X`, take `Y = X ×_S T` with the pullback of `D`.
See more: ngo-lemme-fondamental, 4.4.1.
Catalogue: nt-con-spectral-curve. -/
def spectralCurve {Y : Scheme.{u}} {D : Y.Modules} (hD : D.IsInvertible) {r : ℕ}
    (a : ∀ i : Fin r, Γ(tensorPower D (i + 1), ⊤)) : Over Y :=
  Over.mk (ComplementaryLemmas.SpectralCurve.gluingData a hD).toBase

end AlgebraicGeometry
