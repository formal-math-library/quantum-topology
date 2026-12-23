import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
import Canon.Topology.Homotopy.HCofibration
import Canon.Topology.Category.CompactlyGenerated.Equivariant
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyFiberLoops
import Canon.Lemmas.Spectrum.LoopMapBijective


universe w u v

open CategoryTheory OnePoint Topology

noncomputable section

open unitInterval

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]

def IsHCofibration {A B : OrthogonalGSpectrum.{0} G} (f : A ⟶ B) : Prop :=
  ∀ ⦃X : OrthogonalGSpectrum.{0} G⦄ (φ : B ⟶ X)
    (AI : Tensor A (ContAction.addBasepoint.obj (ContAction.trivial G (TopCat.of (ULift.{0} I)))))
    (BI : Tensor B (ContAction.addBasepoint.obj (ContAction.trivial G (TopCat.of (ULift.{0} I)))))
    (H : AI.obj ⟶ X),
    (∀ n x, H.hom.hom.f n ((AI.e n).symm (SmashProduct.mk _ _ x (Sum.inl (ULift.up 0)))) =
      φ.hom.hom.f n (f.hom.hom.f n x)) →
    ∃ H' : BI.obj ⟶ X,
      (∀ n y, H'.hom.hom.f n ((BI.e n).symm (SmashProduct.mk _ _ y (Sum.inl (ULift.up 0)))) =
        φ.hom.hom.f n y) ∧
      ∀ n x a, H'.hom.hom.f n ((BI.e n).symm (SmashProduct.mk _ _ (f.hom.hom.f n x) a)) =
        H.hom.hom.f n ((AI.e n).symm (SmashProduct.mk _ _ x a))

end OrthogonalGSpectrum

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {X Y Z : GPrespectrum.{w, u, v} 𝒰}

def IsPrespectrumHCofibration (f : X ⟶ Y) : Prop :=
  ∀ ⦃E : GPrespectrum.{w, u, v} 𝒰⦄ (φ : Y ⟶ E) (H : TensorHom I X.toPrespectrum E.toPrespectrum),
    (∀ V g t x, H.map V (t, X.act V g x) = E.act V g (H.map V (t, x))) →
    (∀ V x, H.map V (0, x) = φ.toHom.map V (f.toHom.map V x)) →
    ∃ H' : TensorHom I Y.toPrespectrum E.toPrespectrum,
      (∀ V g t y, H'.map V (t, Y.act V g y) = E.act V g (H'.map V (t, y))) ∧
      (∀ V y, H'.map V (0, y) = φ.toHom.map V y) ∧
      ∀ V t x, H'.map V (t, f.toHom.map V x) = H.map V (t, x)

inductive ConeRel (f : X ⟶ Y) (V : 𝒰.indexingSet) :
    (I × X.space V) ⊕ Y.space V → (I × X.space V) ⊕ Y.space V → Prop
  | apex (x : X.space V) : ConeRel f V (.inl (0, x)) (.inr (Y.base V))
  | base (t : I) : ConeRel f V (.inl (t, X.base V)) (.inr (Y.base V))
  | glue (x : X.space V) : ConeRel f V (.inl (1, x)) (.inr (f.toHom.map V x))

structure MappingCone (f : X ⟶ Y) (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s) where
  obj : GPrespectrum.{w, u, v} 𝒰
  incl : Y ⟶ obj
  cone : ∀ V, C(I × X.space V, obj.space V)
  cone_act : ∀ V g t x, cone V (t, X.act V g x) = obj.act V g (cone V (t, x))
  cone_structureMap : ∀ V W h t x s,
    cone W (t, X.structureMap V W h (x, s)) = obj.structureMap V W h (cone V (t, x), s)
  isQuotientMap : ∀ V, IsQuotientMap (Sum.elim (cone V) (incl.toHom.map V))
  eq_iff : ∀ V a b, Sum.elim (cone V) (incl.toHom.map V) a =
    Sum.elim (cone V) (incl.toHom.map V) b ↔ Relation.EqvGen (ConeRel f V) a b
  proj : obj ⟶ Z
  proj_cone : ∀ V t x, proj.toHom.map V (cone V (t, x)) = P.map V (x, circleQuot t)
  proj_incl : ∀ V y, proj.toHom.map V (incl.toHom.map V y) = Z.base V

structure SmashMappingCone (f : X ⟶ Y) (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s)
    extends MappingCone f P where
  isSmash : P.IsSmash

def homotopyFiber (f : X ⟶ Y) : GPrespectrum.{w, u, v} 𝒰 where
  space V := (f.toHom.map V).HomotopyFiberOver (Y.base V)
  base V := ⟨(.const I (Y.base V), X.base V), rfl, (f.toHom.map_base V).symm⟩
  structureMap V W h := ⟨fun p => ⟨((Y.structureMap V W h).comp (p.1.1.1.prodMk (.const I p.2)),
      X.structureMap V W h (p.1.1.2, p.2)), by simp [p.1.2.1, Y.structureMap_base],
      by simp [p.1.2.2, f.toHom.map_structureMap]⟩,
    ((ContinuousMap.continuous_of_continuous_uncurry _ (by
        exact (Y.structureMap V W h).continuous.comp (((continuous_subtype_val.comp
          continuous_fst.fst).fst.eval continuous_snd).prodMk continuous_fst.snd))).prodMk
      ((X.structureMap V W h).continuous.comp ((continuous_subtype_val.comp
        continuous_fst).snd.prodMk continuous_snd))).subtype_mk _⟩
  structureMap_base V W h a := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.structureMap_base V W h a) (X.structureMap_base V W h a)
  structureMap_infty V W h p := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.structureMap_infty V W h _) (X.structureMap_infty V W h _)
  structureMap_self V p := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.structureMap_self V _) (X.structureMap_self V _)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ p a b := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ _ a b)
    (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ _ a b)
  act V g p := ⟨(⟨fun t => Y.act V g (p.1.1 t), (Y.continuous_act V).comp
      (continuous_const.prodMk p.1.1.continuous)⟩, X.act V g p.1.2),
    by simp [p.2.1, Y.act_base], by simp [p.2.2, f.map_act]⟩
  continuous_act V := ((ContinuousMap.continuous_of_continuous_uncurry _ (by
      exact (Y.continuous_act V).comp (continuous_fst.fst.prodMk
        ((continuous_subtype_val.comp continuous_fst.snd).fst.eval continuous_snd)))).prodMk
      ((X.continuous_act V).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _
  act_one V p := Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => Y.act_one V _) (X.act_one V _)
  act_mul V g k p := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.act_mul V g k _) (X.act_mul V g k _)
  act_base V g := Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => Y.act_base V g)
    (X.act_base V g)
  structureMap_act V W h g p a b hb := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.structureMap_act V W h g _ a b hb)
    (X.structureMap_act V W h g _ a b hb)

def homotopyFiber.inclOf (f : X ⟶ Y) {L : GPrespectrum.{w, u, v} 𝒰}
    (m : ∀ W, C(L.space W × OnePoint ℝ, Y.space W))
    (hbase : ∀ W s, m W (L.base W, s) = Y.base W) (hinfty : ∀ W x, m W (x, ∞) = Y.base W)
    (hact : ∀ W g x s, m W (L.act W g x, s) = Y.act W g (m W (x, s)))
    (hσ : ∀ V W h x r s,
      m W (L.structureMap V W h (x, r), s) = Y.structureMap V W h (m V (x, s), r)) :
    L ⟶ homotopyFiber f where
  toHom :=
    { map V := ⟨fun ω => ⟨((m V).comp ((ContinuousMap.const I ω).prodMk circleQuot), X.base V),
          by simp [(circleQuot_eq_infty_iff 0).2 (.inl rfl), hinfty],
          by simp [(circleQuot_eq_infty_iff 1).2 (.inr rfl), hinfty, f.toHom.map_base]⟩,
        ((ContinuousMap.continuous_of_continuous_uncurry _ (by
          exact (m V).continuous.comp (continuous_fst.prodMk
            (circleQuot.continuous.comp continuous_snd)))).prodMk continuous_const).subtype_mk _⟩
      map_base V := Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => hbase V _) rfl
      map_structureMap V W h p := Subtype.ext <| Prod.ext
        (ContinuousMap.ext fun _ => hσ V W h _ _ _)
        (X.structureMap_base V W h _).symm }
  map_act V g ω := Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => hact V g ω _)
    (X.act_base V g).symm

def homotopyFiber.incl (f : X ⟶ Y) {L : GPrespectrum.{w, u, v} 𝒰}
    (P : L.Pairing Y (∞ : OnePoint ℝ) fun _ s => s) : L ⟶ homotopyFiber f :=
  homotopyFiber.inclOf f P.map P.map_base P.map_infty P.map_act P.map_structureMap

structure Cofiber (f : X ⟶ Y) where
  obj : GPrespectrum.{w, u, v} 𝒰
  quot : Y ⟶ obj
  isQuotientMap : ∀ V, IsQuotientMap (quot.toHom.map V)
  eq_iff : ∀ V y y', quot.toHom.map V y = quot.toHom.map V y' ↔
    y = y' ∨ (y ∈ Set.range (f.toHom.map V) ∧ y' ∈ Set.range (f.toHom.map V))

variable {P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s} (H : Subgroup G) (T : 𝒰.indexingSet)
  (n : ℕ)

def MappingCone.connecting {f : X ⟶ Y} (C : MappingCone f P) (hP : P.IsSmash)
    (hσ : Function.Bijective (P.classMap H T n (Fin.last n))) :
    C.obj.homotopyGroup H T (n + 1) → X.homotopyGroup H T n :=
  fun c => (Equiv.ofBijective _ hσ).symm (StableClasses.map C.proj c)

/-- The connecting homomorphism `∂ = π_k^H(i) ∘ α⁻¹ : π_{k+1}^H(Y) → π_k^H(F(f))` of a morphism
`f : X ⟶ Y`: the inverse of the loop isomorphism of `Y`, followed by the map induced by the
inclusion `i : ΩY → F(f)`, `ω ↦ (ω ∘ circleQuot, *)`.

See more: schwede-global-homotopy-theory p.264
See more: schwede-global-homotopy-theory p.264
Convention: stated for `G`-prespectra on any `G`-universe and any subgroup `H`, `H = ⊤` being the source's case; any indexing space `T`, the degree being `n - T`; for `T` fixed by `H` it is the integer `k = n - dim T`, every integer occurs, and `lineEquiv` makes the choice of `n`, `T` harmless. -/
def homotopyFiber.connecting (f : X ⟶ Y) :
    Y.homotopyGroup H T (n + 1) → (homotopyFiber f).homotopyGroup H T n :=
  fun y => StableClasses.map (homotopyFiber.inclOf f (loopEvalMap Y) (fun _ _ => rfl)
    (fun _ ω => ω.2) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl))
    ((Equiv.ofBijective _ (loopMap_bijective Y H T n)).symm y)

def Cofiber.connecting {f : X ⟶ Y} (_hf : IsPrespectrumHCofibration f) (C : MappingCone f P)
    (hP : P.IsSmash)
    (hσ : Function.Bijective (P.classMap H T n (Fin.last n))) (Q : Cofiber f) (c : C.obj ⟶ Q.obj)
    (_hci : ∀ V y, c.toHom.map V (C.incl.toHom.map V y) = Q.quot.toHom.map V y)
    (_hcc : ∀ V t x, c.toHom.map V (C.cone V (t, x)) = Q.obj.base V)
    (hc : Function.Bijective (StableClasses.map c :
      C.obj.homotopyGroup H T (n + 1) → Q.obj.homotopyGroup H T (n + 1))) :
    Q.obj.homotopyGroup H T (n + 1) → X.homotopyGroup H T n :=
  fun q => C.connecting H T n hP hσ ((Equiv.ofBijective _ hc).symm q)

end CoordinateFree.GPrespectrum
