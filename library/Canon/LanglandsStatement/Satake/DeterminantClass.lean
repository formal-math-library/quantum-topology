/-
The determinant line on the lattice ambient varieties and its Chern class.
-/
import Canon.ClassicalLanglands.ChernClass.CocycleLine
import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.Lemmas.ClassicalLanglands.ChernClass.Dual

/-!
# The determinant line on the lattice ambient

A point of the `j`-th factor of the lattice ambient of level `N` is a subspace `V` of
`t⁻ᴺ Λ₀ / tᴺ Λ₀`; for a lattice `L` it is `L / tᴺ Λ₀`. The determinant line is the very ample line
with fibre `det(t⁻ᴺ Λ₀ / L)`, whose sections are the Plücker coordinates. Its dual is the relative
determinant `det(L/(L ∩ Λ₀)) ⊗ det(Λ₀/(L ∩ Λ₀))⁻¹`, up to a constant line.

## Main definitions

* `LanglandsStatement.MatrixRealisation.determinantLine`: the determinant line.
* `LanglandsStatement.MatrixRealisation.determinantClass`: the class of the relative determinant in
  de Rham cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace ClassicalLanglands

namespace LanglandsStatement

section Chart

variable (K : Type u) [CommRing K] (ι : Type u) (d : ℕ)

/-- The chart of a Plücker coordinate. -/
abbrev pluckerChart (J : Fin d → ι) : (Grassmannian.scheme K ι d).Opens :=
  Proj.basicOpen (Grassmannian.grading K ι d) (Grassmannian.coordinate J)

/-- The quotient of two Plücker coordinates on the chart of the second. -/
def pluckerRatio (J J' : Fin d → ι) : Γ(Grassmannian.scheme K ι d, pluckerChart K ι d J) :=
  (Proj.awayToSection (Grassmannian.grading K ι d) (Grassmannian.coordinate J)).hom
    (HomogeneousLocalization.Away.mk _ (Grassmannian.coordinate_mem_grading J) 1
      (Grassmannian.coordinate J')
      (by rw [one_smul]; exact Grassmannian.coordinate_mem_grading J'))

/-- The quotient of a coordinate by itself is one. -/
theorem pluckerRatio_self (J : Fin d → ι) : pluckerRatio K ι d J J = 1 := by
  rw [pluckerRatio, ← map_one (Proj.awayToSection (Grassmannian.grading K ι d)
    (Grassmannian.coordinate J)).hom]
  refine congrArg _ (HomogeneousLocalization.val_injective _ ?_)
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  simp only [pow_one]
  exact Localization.mk_self
    (⟨Grassmannian.coordinate J, Submonoid.mem_powers _⟩ :
      Submonoid.powers (Grassmannian.coordinate (k := K) J))

/-- Quotients of coordinates multiply where both charts are present. -/
theorem pluckerRatio_mul (J J' J'' : Fin d → ι) (T : (Grassmannian.scheme K ι d).Opens)
    (h : T ≤ pluckerChart K ι d J) (h' : T ≤ pluckerChart K ι d J') :
    restrictFun h (pluckerRatio K ι d J J'') =
      restrictFun h' (pluckerRatio K ι d J' J'') * restrictFun h (pluckerRatio K ι d J J') := by
  let 𝒜 := Grassmannian.grading K ι d
  let p := Grassmannian.coordinate (k := K) J
  let q := Grassmannian.coordinate (k := K) J'
  let r := Grassmannian.coordinate (k := K) J''
  have hle : T ≤ Proj.basicOpen 𝒜 (p * q) := by
    rw [Proj.basicOpen_mul]; exact le_inf h h'
  have e : ∀ (f f' : Fin d → ι) (y : HomogeneousLocalization.Away 𝒜 (Grassmannian.coordinate f))
      (hx : p * q = Grassmannian.coordinate f * Grassmannian.coordinate f')
      (hf : T ≤ pluckerChart K ι d f),
      restrictFun hf ((Proj.awayToSection 𝒜 (Grassmannian.coordinate f)).hom y) =
        restrictFun hle ((Proj.awayToSection 𝒜 (p * q)).hom (HomogeneousLocalization.awayMap 𝒜
          (Grassmannian.coordinate_mem_grading f') hx y)) := by
    intro f f' y hx hf
    have := congrArg (fun m => restrictFun hle (m.hom y)) (Proj.awayMap_awayToSection 𝒜
      (Grassmannian.coordinate_mem_grading f') hx)
    refine Eq.trans ?_ this.symm
    exact (restrictFun_restrictFun _ hle _).symm
  unfold pluckerRatio
  rw [e J J' _ rfl h, e J J' _ rfl h, e J' J _ (mul_comm p q) h', ← map_mul, ← map_mul]
  refine congrArg (fun z => restrictFun hle ((Proj.awayToSection 𝒜 (p * q)).hom z))
    (HomogeneousLocalization.val_injective _ ?_)
  simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_awayMap_mk, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
  show p * q * (p * q) * (r * q) = p * q * ((r * p) * (q * q))
  ring

end Chart

section Pull

variable {Z P S : Scheme.{u}} (π : Z ⟶ S) (e : P ⟶ S) [IsOpenImmersion e]

/-- A function on an open of `P`, moved to `S` along an open immersion and pulled back to `Z`. -/
def pullFun (D : P.Opens) : Γ(P, D) →+* Γ(Z, π ⁻¹ᵁ (e ''ᵁ D)) :=
  ((e.appIso D).inv ≫ π.app (e ''ᵁ D)).hom

/-- Pulling back commutes with restriction. -/
theorem pullFun_restrictFun {D D' : P.Opens} (h : D' ≤ D) (s : Γ(P, D)) :
    pullFun π e D' (restrictFun h s) =
      restrictFun (π.preimage_mono (e.image_mono h)) (pullFun π e D s) := by
  show (P.presheaf.map (homOfLE h).op ≫ (e.appIso D').inv ≫ π.app (e ''ᵁ D')).hom s = _
  rw [e.appIso_inv_naturality_assoc, Scheme.Hom.naturality]
  rfl

end Pull

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count) (N : ℕ)

/-- A dimension and a list of that many slots: a Plücker chart of the `j`-th factor. -/
abbrev ChartIndex : Type u :=
  Σ d : ULift.{u} (Fin (Fintype.card (ρ.Slots j N) + 1)), (Fin d.down → ρ.Slots j N)

/-- The inclusion of the Grassmannian of one dimension in the `j`-th factor. -/
abbrev factorInjection (d : Fin (Fintype.card (ρ.Slots j N) + 1)) :
    Grassmannian.scheme k (ρ.Slots j N) d ⟶ (latticeFactor k (ρ.Slots j N)).left :=
  Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
    Grassmannian.scheme k (ρ.Slots j N) d) d

/-- The inclusion is an open immersion. -/
theorem isOpenImmersion_factorInjection (d : Fin (Fintype.card (ρ.Slots j N) + 1)) :
    IsOpenImmersion (ρ.factorInjection j N d) := by
  unfold factorInjection
  exact Scheme.IsLocallyDirected.instIsOpenImmersionι (Discrete.functor fun d : Fin (Fintype.card (ρ.Slots j N) + 1) => Grassmannian.scheme k (ρ.Slots j N) d) ⟨d⟩

attribute [local instance] isOpenImmersion_factorInjection

/-- The projection to the `j`-th factor. -/
abbrev factorProjection :
    (ρ.latticeAmbient N k).left ⟶ (latticeFactor k (ρ.Slots j N)).left :=
  (Pi.π (fun j : Fin ρ.count => latticeFactor k (ρ.Slots j N)) j).left

/-- The part of the ambient over a Plücker chart of the `j`-th factor. -/
def ambientChart (a : ρ.ChartIndex j N) : (ρ.latticeAmbient N k).left.Opens :=
  ρ.factorProjection j N ⁻¹ᵁ
    (ρ.factorInjection j N a.1.down ''ᵁ pluckerChart k (ρ.Slots j N) a.1.down a.2)

/-- The cocycle of `det V`: on two charts of one dimension the quotient of the two coordinates;
charts of different dimensions do not meet. -/
def determinantCocycle (a b : ρ.ChartIndex j N) :
    Γ((ρ.latticeAmbient N k).left, ρ.ambientChart j N a ⊓ ρ.ambientChart j N b) :=
  if h : a.1 = b.1 then
    restrictFun inf_le_left (pullFun (ρ.factorProjection j N) (ρ.factorInjection j N a.1.down) _
      (pluckerRatio k (ρ.Slots j N) a.1.down a.2 (h ▸ b.2)))
  else 1

/-- Charts of different dimensions do not meet. -/
theorem le_bot_of_chart {a b : ρ.ChartIndex j N} (h : a.1 ≠ b.1)
    {T : (ρ.latticeAmbient N k).left.Opens} (ha : T ≤ ρ.ambientChart j N a)
    (hb : T ≤ ρ.ambientChart j N b) : T ≤ ⊥ := by
  intro x hx
  have h1 : ρ.factorProjection j N x ∈ (ρ.factorInjection j N a.1.down).opensRange ⊓
      (ρ.factorInjection j N b.1.down).opensRange := by
    obtain ⟨y, -, hy⟩ := ha hx
    obtain ⟨z, -, hz⟩ := hb hx
    exact ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
  exact ((disjoint_opensRange_sigmaι
    (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) => Grassmannian.scheme k (ρ.Slots j N) d)
    a.1.down b.1.down fun e => h (ULift.ext _ _ e)).le_bot h1).elim

/-- A chart meets itself with quotient one. -/
theorem determinantCocycle_self (a : ρ.ChartIndex j N) : ρ.determinantCocycle j N a a = 1 := by
  simp only [determinantCocycle, dite_true, pluckerRatio_self, map_one]
  exact map_one _

/-- The quotients form a cocycle. -/
theorem determinantCocycle_mul (a b c : ρ.ChartIndex j N)
    (T : (ρ.latticeAmbient N k).left.Opens) (ha : T ≤ ρ.ambientChart j N a)
    (hb : T ≤ ρ.ambientChart j N b) (hc : T ≤ ρ.ambientChart j N c) :
    restrictFun (le_inf ha hc) (ρ.determinantCocycle j N a c) =
      restrictFun (le_inf hb hc) (ρ.determinantCocycle j N b c) *
        restrictFun (le_inf ha hb) (ρ.determinantCocycle j N a b) := by
  have hempty : T ≤ ⊥ → Subsingleton Γ((ρ.latticeAmbient N k).left, T) := fun hT => by
    rw [le_bot_iff] at hT
    subst hT
    exact CommRingCat.subsingleton_of_isTerminal
      ((ρ.latticeAmbient N k).left.sheaf.isTerminalOfEmpty)
  by_cases hab : a.1 = b.1
  swap
  · have := hempty (ρ.le_bot_of_chart j N hab ha hb)
    exact Subsingleton.elim _ _
  by_cases hbc : b.1 = c.1
  swap
  · have := hempty (ρ.le_bot_of_chart j N hbc hb hc)
    exact Subsingleton.elim _ _
  obtain ⟨d, J⟩ := a
  obtain ⟨d', J'⟩ := b
  obtain ⟨d'', J''⟩ := c
  obtain rfl : d = d' := hab
  obtain rfl : d = d'' := hbc
  simp only [determinantCocycle, dite_true]
  let P := Grassmannian.scheme k (ρ.Slots j N) d.down
  let π := ρ.factorProjection j N
  let e := ρ.factorInjection j N d.down
  let D : P.Opens := pluckerChart k (ρ.Slots j N) d.down J ⊓ pluckerChart k (ρ.Slots j N) d.down J'
  have hT : T ≤ π ⁻¹ᵁ (e ''ᵁ D) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := ha hx
    obtain ⟨z, hz, hzx⟩ := hb hx
    obtain rfl : y = z := e.isOpenEmbedding.injective (hyx.trans hzx.symm)
    exact ⟨y, ⟨hy, hz⟩, hyx⟩
  have key := congrArg (fun s => restrictFun hT (pullFun π e D s))
    (pluckerRatio_mul k (ρ.Slots j N) d.down J J' J'' D inf_le_left inf_le_right)
  simp only [map_mul, pullFun_restrictFun, restrictFun_restrictFun] at key
  refine (restrictFun_restrictFun _ _ _).trans (key.trans ?_)
  exact congrArg₂ (· * ·) (restrictFun_restrictFun _ _ _).symm (restrictFun_restrictFun _ _ _).symm

/-- The **determinant line** `L_det` of the `j`-th representation on the ambient of level `N`. The
`j`-th factor of the ambient is a piece of the Sato Grassmannian of `k((t))^{n j}`: its points are
the subspaces `L / tᴺ Λ₀` of the window `t⁻ᴺ Λ₀ / tᴺ Λ₀`, for the lattices `L` between `tᴺ Λ₀` and
`t⁻ᴺ Λ₀`. The fibre at `L` is the top exterior power `det(t⁻ᴺ Λ₀ / L)` of the quotient, the relative
determinant `λ(t⁻ᴺ Λ₀, L)` of Beilinson–Drinfeld, which is `λ(Λ₀, L)` times the constant line
`det(t⁻ᴺ Λ₀ / Λ₀)`. The Plücker coordinates are its global sections: a section is given on each
Plücker chart by its quotient by the coordinate of the chart, so two of these functions differ by
the quotient of the two coordinates.

See more: beilinson-drinfeld-hitchin p.344
See more: zhu-intro-affine-grassmannians p.19
See more: zhu-intro-affine-grassmannians p.20
Convention: `det(t⁻ᴺΛ₀/L)`, very ample as on pp. 18 and 20; the formula of p. 19 on `{Λ₀} × Gr` gives its dual. One line for each representation of the family, where the source has one faithful one. Given level by level, also at subspaces not stable under `t`; the lattices in it make up `Gr`. -/
def determinantLine : (ρ.latticeAmbient N k).left.Modules :=
  cocycleLine (ρ.ambientChart j N) fun a b =>
    restrictFun (le_inf inf_le_right inf_le_left) (ρ.determinantCocycle j N b a)

/-- The charts cover the ambient. -/
theorem iSup_ambientChart : iSup (ρ.ambientChart j N) = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  let C := sigmaOpenCover.{u} (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
    Grassmannian.scheme k (ρ.Slots j N) d)
  obtain ⟨d, y, hy⟩ : ∃ (d : Fin (Fintype.card (ρ.Slots j N) + 1))
      (y : Grassmannian.scheme k (ρ.Slots j N) d),
      ρ.factorInjection j N d y = ρ.factorProjection j N x :=
    C.exists_eq (ρ.factorProjection j N x)
  obtain ⟨J, hJ⟩ := Opens.mem_iSup.1 ((Grassmannian.iSup_basicOpen_coordinate k (ρ.Slots j N) d).ge
    (show y ∈ (⊤ : (Grassmannian.scheme k (ρ.Slots j N) d).Opens) from trivial))
  exact Opens.mem_iSup.2 ⟨⟨ULift.up d, J⟩, y, hJ, hy⟩

/-- The determinant line is a line bundle. -/
theorem hasFrames_determinantLine : HasFrames (ρ.determinantLine j N) :=
  hasFrames_cocycleLine (X := ρ.latticeAmbient N k) (ρ.iSup_ambientChart j N)
    (fun a => by rw [determinantCocycle_self, map_one]) fun a b c T ha hb hc => by
      simp only [restrictFun_restrictFun]
      exact (ρ.determinantCocycle_mul j N c b a T hc hb ha).trans (mul_comm _ _)

variable [CharZero k]

/-- The **first Chern class of the relative determinant** of the `j`-th representation, in the de
Rham cohomology `H² = Ext²(O, O)` of left D-modules of the lattice ambient of level `N`: the class
of `det(L/(L ∩ Λ₀)) ⊗ det(Λ₀/(L ∩ Λ₀))⁻¹` for the lattice `L`, the dual of the determinant line.

See more: standard textbooks
Convention: the class of `det(L/(L ∩ Λ₀)) ⊗ det(Λ₀/(L ∩ Λ₀))⁻¹`, `det(Λ₀ | L)` on Zhu p. 19, so minus that of its dual, the very ample `O(1)`: minus the class of `O(1)` on a curve of lattices where `det V` has degree `-1`. A class of `Gr` is a compatible family of classes on the level ambients. -/
def determinantClass :
    letI := SheafOfModules.hasExt
      (DerivedGeometry.differentialOperatorSheaf (ρ.latticeAmbient N k))
    Abelian.Ext (DerivedGeometry.structureModule (ρ.latticeAmbient N k))
      (DerivedGeometry.structureModule (ρ.latticeAmbient N k)) 2 :=
  chernClass (ρ.latticeAmbient N k) (Scheme.Modules.dual (ρ.determinantLine j N))
    (hasFrames_dual (ρ.hasFrames_determinantLine j N))

end MatrixRealisation

end LanglandsStatement

end
