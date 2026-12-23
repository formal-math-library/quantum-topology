import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating
import Canon.AlgebraicTopology.Spectrum.Symmetric.GradedHom

open CategoryTheory PointedTop

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace WSpace

/-- The levels of the tensor `X ∧ B` of a W-space `X` with a based space `B`: the functor
`A ↦ X(A) ∧ B`, `g ↦ X(g) ∧ B` from `W` to based spaces (the smash product with the quotient
topology of `Top`). It is the underlying functor of MMSS's `X ∧ B`, and it is a W-space
(`ComplementaryLemmas.smashBasedW`).
MMSS's spaces are compactly generated and their smash is formed there; here it is the smash of
`Top` (Canon's `SmashProduct`), as in the standing `Tensor`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7, prose after Definition 1.1); §17, unnumbered (printed p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashBased (X : WT) (B : PointedTop.{0}) : FiniteCW.{0} ⥤ PointedTop.{0} where
  obj A := (X.obj A).smashProduct B
  map g := PointedTop.smashMap (X.map g) (𝟙 B)
  map_id A := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show SmashProduct.mk _ _ ((X.map (𝟙 A)).1 z.1) z.2 = Quot.mk _ z
    rw [X.map_id]
    rfl))
  map_comp g g' := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show SmashProduct.mk _ _ ((X.map (g ≫ g')).1 z.1) z.2 =
      SmashProduct.mk _ _ ((X.map g').1 ((X.map g).1 z.1)) z.2
    rw [X.map_comp]
    rfl))

/-- `X ∧ B` is reduced: it sends the zero map `A → A'` to the zero map `X(A) ∧ B → X(A') ∧ B`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (printed
p. 49, pdf p. 49, prose before Remark 17.4).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBased_map_const (X : WT) (B : PointedTop.{0}) (A A' : FiniteCW.{0}) :
    (smashBased X B).map (ObjectProperty.homMk (const A.obj A'.obj)) =
      const ((smashBased X B).obj A) ((smashBased X B).obj A') :=
  Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show SmashProduct.mk _ _ ((X.map (ObjectProperty.homMk (const A.obj A'.obj))).1 z.1) z.2 =
      SmashProduct.mk _ _ (X.obj A').base B.base
    rw [X.map_const]
    exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩))

/-- The smash product `X ∧ B` of a W-space `X` with a based space `B` is a W-space: the smash
product with `B` carries continuous families of based maps over a compact Hausdorff space to
continuous families.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7). -/
def _root_.ComplementaryLemmas.smashBasedW (X : WT) (B : PointedTop.{0}) :
    ContinuousFunctorOn.{0, 0} IsFiniteCW where
  toFunctor := smashBased X B
  continuous_map A A' _ _ _ _ f hf := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      (f := fun q : _ × (X.obj A × B) =>
        ((X.map (ObjectProperty.homMk (f q.1) : A ⟶ A')).1 q.2.1, q.2.2)) ?_)
    exact ((X.continuous_map A A' f hf).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  map_const := smashBased_map_const X B

/-- The pairing `σ : X(A) ∧ B → X(M)`, `x ∧ b ↦ X(a ↦ φ(a, b))(x)`, of a W-space `X` along a based
map `φ : A ∧ B → M` with `A`, `M` in `W` and `B` locally compact Hausdorff: MMSS's
`σ : X(A) ∧ B → X(A ∧ B)` where `φ` is the smash and `B` lies in `W`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (printed
p. 49, pdf p. 49, prose before Remark 17.4).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashBasedAssembly (X : WT) {A M : FiniteCW.{0}} {B : PointedTop.{0}} [LocallyCompactSpace B]
    [T2Space B] (φ : Pairing A.obj B M.obj) : (smashBased X B).obj A ⟶ X.obj M :=
  ⟨⟨Quot.lift (fun p => (X.assembly φ).toFun p.1 p.2) (fun p q ⟨hp, hq⟩ => by
      have h : ∀ r : X.obj A × B, r.1 = (X.obj A).base ∨ r.2 = B.base →
          (X.assembly φ).toFun r.1 r.2 = (X.obj M).base :=
        fun r hr => hr.elim (fun h => h ▸ (X.assembly φ).base_left r.2)
          (fun h => h ▸ (X.assembly φ).base_right r.1)
      exact (h p hp).trans (h q hq).symm),
    continuous_quot_lift _ (X.assembly φ).continuous_toFun⟩,
    (X.assembly φ).base_left _⟩

/-- The pairing `σ` is natural in the based space `B`: for based maps `h : B → B'` and
`k : M → M'` with `k(φ(a, b)) = ψ(a, h(b))`, `σ_ψ ∘ (X(A) ∧ h) = X(k) ∘ σ_φ`. (Its naturality
in `A` is the naturality of `smashBasedToShift`.)

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedAssembly_natural_right (X : WT) {A M M' : FiniteCW.{0}} {B B' : PointedTop.{0}}
    [LocallyCompactSpace B] [T2Space B] [LocallyCompactSpace B'] [T2Space B']
    (φ : Pairing A.obj B M.obj) (ψ : Pairing A.obj B' M'.obj) (h : B ⟶ B') (k : M ⟶ M')
    (hk : ∀ a b, k.hom.1 (φ.toFun a b) = ψ.toFun a (h.1 b)) :
    PointedTop.smashMap (𝟙 (X.obj A)) h ≫ smashBasedAssembly X ψ =
      smashBasedAssembly X φ ≫ X.map k := by
  refine Subtype.ext (ContinuousMap.ext (Quot.ind fun z => ?_))
  show (X.map (ObjectProperty.homMk (ψ.slice (h.1 z.2)))).1 z.1 =
    (X.map k).1 ((X.map (ObjectProperty.homMk (φ.slice z.2))).1 z.1)
  have e : ObjectProperty.homMk (ψ.slice (h.1 z.2)) =
      (ObjectProperty.homMk (φ.slice z.2) : A ⟶ M) ≫ k :=
    InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun a => (hk a z.2).symm))
  rw [e, X.map_comp]
  rfl

/-- The map of functors `X ∧ B → X(− ∧ B)` with `B` fixed, `x ∧ b ↦ σ(x, b)` at each `A`: here
`− ∧ B` is given as a functor `S : W → W` with based maps `φ_A : A ∧ B → S(A)` natural in `A`
(`S(g)(φ_A(a, b)) = φ_{A'}(g(a), b)`), and `B` is locally compact Hausdorff; MMSS's map is the case
where each `φ_A` is the smash.
That case is met for every `B` in `W`: `S = − ∧ B` (`FiniteCWBased.smashRightW`) with the smash
pairings, and then this map is `FiniteCWBased.smashToShiftW`
(`FiniteCWBased.smashBasedToShift_smashRightW`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (printed
p. 49, pdf p. 49, prose before Remark 17.4).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashBasedToShift (X : WT) (B : PointedTop.{0}) [LocallyCompactSpace B] [T2Space B]
    (S : FiniteCW.{0} ⥤ FiniteCW.{0})
    (φ : ∀ A, Pairing A.obj B (S.obj A).obj)
    (hφ : ∀ {A A' : FiniteCW.{0}} (g : A ⟶ A') (a : A.obj) (b : B),
      (S.map g).hom.1 ((φ A).toFun a b) = (φ A').toFun (g.hom.1 a) b) :
    smashBased X B ⟶ S ⋙ X.toFunctor where
  app A := smashBasedAssembly X (φ A)
  naturality A A' g := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show (X.map (ObjectProperty.homMk ((φ A').slice z.2))).1 ((X.map g).1 z.1) =
      (X.map (S.map g)).1 ((X.map (ObjectProperty.homMk ((φ A).slice z.2))).1 z.1)
    have e : g ≫ ObjectProperty.homMk ((φ A').slice z.2) =
        ObjectProperty.homMk ((φ A).slice z.2) ≫ S.map g :=
      InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun a => (hφ g a z.2).symm))
    have h1 := congrArg (fun f => f.1 z.1) (X.map_comp g (ObjectProperty.homMk ((φ A').slice z.2)))
    have h2 := congrArg (fun f => f.1 z.1)
      (X.map_comp (ObjectProperty.homMk ((φ A).slice z.2)) (S.map g))
    rw [e] at h1
    exact h1.symm.trans h2))

/-- Bridge to the standing `Tensor`: through `levelHomeo`, the maps `(X ∧ K₊)(g)` of any
`T : Tensor` are the maps `X(g) ∧ K₊` of `smashBased X K₊`, `K₊ = K ⊔ {+}` based at `+`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem Tensor.levelHomeo_map_smashBased (T : Tensor) (X : WT) (K : CompHaus.{0})
    {A A' : FiniteCW.{0}} (g : A ⟶ A') (w : ((T.obj.obj X).obj K).obj A) :
    T.levelHomeo X K A' ((((T.obj.obj X).obj K).map g).1 w) =
      ((smashBased X ⟨K ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩).map g).1 (T.levelHomeo X K A w) := by
  rw [T.levelHomeo_mapW]
  generalize T.levelHomeo X K A w = q
  induction q using Quot.ind
  rfl

end WSpace
