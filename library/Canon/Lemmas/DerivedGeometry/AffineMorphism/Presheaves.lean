import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SmoothPoints.MapPoint
import Canon.Lemmas.FurtherTheory.AffineMorphism.Categories
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.NerveEdges
import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Affine morphisms of classical prestacks with base changes in a property

A classical prestack is the nerve of a category over a category of algebras.  The initial points of
the fibre product of such a prestack with an affine are the universal arrows, so a map of classical
prestacks is affine with base changes in a property of maps of algebras exactly when it has
universal arrows with this property.  For presheaves of sets this is Mathlib's notion.

## Main definitions

* `DerivedGeometry.fibreArrow c`: the map carried by a point of the fibre product with an affine.

## Main results

* `DerivedGeometry.bijective_fibreArrow`: for an initial point it is universal.
* `DerivedGeometry.isAffineMorphismWith_nerveMap_iff`: classical prestacks.
* `DerivedGeometry.leftFibrations_nerveMap_π`: the elements of a presheaf form a prestack.
* `DerivedGeometry.isAffineMorphismWith_presheaf_iff`: presheaves of sets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

/-- A point of the affine of `y` is determined by the map that it carries. -/
theorem slicePoint_ext {X : SSet.{u}} {y : X _⦋0⦌}
    {s t : (altSlice (SSet.const y : Δ[0] ⟶ X)) _⦋0⦌}
    (h : (slicePointEdge s).edge = (slicePointEdge t).edge) : s = t := by
  have h₁ : s.1.1 = t.1.1 := by
    let i : (Δ[1] : SSet.{u}) ⟶ (Δ[0] ⊗ Δ[0]) ⊗ Δ[1] :=
      lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1])
    have hi : snd _ _ ≫ i = 𝟙 _ := by
      ext n x
      rfl
    have h' : i ≫ s.1.1 = i ≫ t.1.1 := yonedaEquiv.injective h
    rw [← Category.id_comp s.1.1, ← Category.id_comp t.1.1, ← hi, Category.assoc, Category.assoc,
      h']
  refine Subtype.ext (Prod.ext h₁ ?_)
  have h₂ := s.2.2.symm.trans ((congrArg (fun f => ι₁ ≫ f) h₁).trans t.2.2)
  simpa using congrArg
    (fun f => lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]) ≫ f) h₂

/-- The point given by an edge carries that edge. -/
theorem slicePointEdge_slicePointOfEdge {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    (slicePointEdge (slicePointOfEdge e)).edge = e.edge :=
  (congrArg SSet.yonedaEquiv ((lift_snd_assoc _ _ _).trans (Category.id_comp _))).trans
    (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge)

section Nerve

variable {E E' : Type (u + 1)} [Category.{u} E] [Category.{u} E'] {R : E' ⥤ E}
  {y : (nerve E) _⦋0⦌}

/-- The arrow from `y` carried by a point of the fibre product with the affine of `y`. -/
def fibreArrow (c : (pointFibreProduct (nerveMap R) y : SSet.{u + 1}) _⦋0⦌) :
    nerveEquiv y ⟶ R.obj (nerveEquiv c.1.1) :=
  nerve.homEquiv ((slicePointEdge c.1.2).ofEq rfl c.2.symm)

/-- An edge of the fibre product is a factorisation of the arrow of its end through that of its
start. -/
theorem fibreArrow_comp {c d : (pointFibreProduct (nerveMap R) y : SSet.{u + 1}) _⦋0⦌}
    (μ : SSet.Edge c d) :
    fibreArrow c ≫ R.map (nerve.homEquiv
        (μ.map ((pointFibreProduct (nerveMap R) y).ι ≫ fst _ _))) = fibreArrow d := by
  obtain ⟨D, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_slicePointEdge
    (μ.map ((pointFibreProduct (nerveMap R) y).ι ≫ snd _ _))
  have hs := nerve.homEquiv_comp (s.ofEq (f₀₁ := (slicePointEdge c.1.2).ofEq rfl c.2.symm)
    (f₁₂ := (μ.map ((pointFibreProduct (nerveMap R) y).ι ≫ fst _ _)).map (nerveMap R))
    (f₀₂ := D.ofEq rfl d.2.symm) rfl μ.edge.2.symm rfl)
  have ht := nerve.homEquiv_comp (t.ofEq (f₀₁ := SSet.Edge.id y)
    (f₁₂ := (slicePointEdge d.1.2).ofEq rfl d.2.symm) (f₀₂ := D.ofEq rfl d.2.symm) rfl rfl rfl)
  exact ((congrArg (fibreArrow c ≫ ·) (homEquiv_map_nerveMap R _).symm).trans hs).trans
    (ht.symm.trans ((congrArg (· ≫ _) (nerve.homEquiv_id y)).trans (Category.id_comp _)))

/-- **The arrow of an initial point of the fibre product is universal.** -/
theorem bijective_fibreArrow {c : (pointFibreProduct (nerveMap R) y : SSet.{u + 1}) _⦋0⦌}
    (hc : IsStronglyInitial c) (w : E') :
    Function.Bijective fun g : nerveEquiv c.1.1 ⟶ w => fibreArrow c ≫ R.map g := by
  let P := pointFibreProduct (nerveMap R) y
  constructor
  · intro g g' h
    have hπ : leftFibrations (P.ι ≫ fst _ _) :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
        (isPullback_fibreProduct (nerveMap R) (altSlice.forget (SSet.const y))).flip
        (altSlice.leftFibrations_forget _)
    have key (g : nerveEquiv c.1.1 ⟶ w) : ∃ (s : (altSlice (SSet.const y)) _⦋0⦌)
        (hs : (nerveMap R).app (op ⦋0⦌) (nerveEquiv.symm w) = (altSlice.forget _).app _ s)
        (μ : SSet.Edge (X := (P : SSet.{u + 1})) c ⟨(nerveEquiv.symm w, s), hs⟩),
          nerve.homEquiv (μ.map (P.ι ≫ fst _ _)) = g := by
      obtain ⟨⟨⟨a, s⟩, hs⟩, ha, μ, hμ⟩ := LeftClass.exists_edge_from hπ (t := c) rfl
        (nerve.homEquiv.symm (show nerveEquiv c.1.1 ⟶ nerveEquiv (nerveEquiv.symm w) from g))
      obtain rfl : a = nerveEquiv.symm w := ha
      have hμ' : μ.map (P.ι ≫ fst _ _) = nerve.homEquiv.symm
          (show nerveEquiv c.1.1 ⟶ nerveEquiv (nerveEquiv.symm w) from g) := SSet.Edge.ext hμ
      exact ⟨s, hs, μ, (congrArg nerve.homEquiv hμ').trans (nerve.homEquiv.apply_symm_apply _)⟩
    obtain ⟨s, hs, μ, hμ⟩ := key g
    obtain ⟨s', hs', μ', hμ'⟩ := key g'
    have hd : fibreArrow (⟨(nerveEquiv.symm w, s), hs⟩ : (P : SSet.{u + 1}) _⦋0⦌) =
        fibreArrow (⟨(nerveEquiv.symm w, s'), hs'⟩ : (P : SSet.{u + 1}) _⦋0⦌) :=
      (fibreArrow_comp μ).symm.trans (((congrArg (fun m => fibreArrow c ≫ R.map m) hμ).trans
        (h.trans (congrArg (fun m => fibreArrow c ≫ R.map m) hμ').symm)).trans
          (fibreArrow_comp μ'))
    obtain rfl : s = s' := slicePoint_ext (congrArg SSet.Edge.edge (nerve.homEquiv.injective hd))
    obtain ⟨t⟩ := LeftClass.nonempty_compStruct_id hc μ μ'
    have hid := (congrArg nerve.homEquiv (SSet.Edge.map_id
      (⟨(nerveEquiv.symm w, s), hs⟩ : (P : SSet.{u + 1}) _⦋0⦌) (P.ι ≫ fst _ _))).trans
        (nerve.homEquiv_id _)
    exact hμ.symm.trans ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hid.symm).trans
      ((nerve.homEquiv_comp (t.map (P.ι ≫ fst _ _))).trans hμ')))
  · intro k
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective y
    let v : (nerve E) _⦋0⦌ := nerveEquiv.symm (R.obj w)
    have hv : (nerveMap R).app (op ⦋0⦌) (nerveEquiv.symm w) = v := ComposableArrows.ext₀ rfl
    let d : (P : SSet.{u + 1}) _⦋0⦌ :=
      ⟨(nerveEquiv.symm w, slicePointOfEdge (nerve.edgeMk k)),
        hv.trans (SSet.yonedaEquiv_const v).symm⟩
    obtain ⟨μ⟩ := hc.nonempty_edge d
    refine ⟨nerve.homEquiv (μ.map (P.ι ≫ fst _ _)), (fibreArrow_comp μ).trans ?_⟩
    refine (congrArg nerve.homEquiv
      (SSet.Edge.ext ?_ : _ = (nerve.edgeMk k).ofEq rfl hv.symm)).trans ?_
    · exact slicePointEdge_slicePointOfEdge (nerve.edgeMk k)
    · exact (show _ = nerve.homEquiv (nerve.edgeMk k) from rfl).trans (nerve.homEquiv_edgeMk k)

variable {D : Type (u + 1)} [Category.{u} D] (Q : E ⥤ D) (W : MorphismProperty D)

/-- A property of the image of an arrow does not see equalities of its ends. -/
theorem map_eqToHom_iff {a b c d : E} (h : a = b) (f : b ⟶ c) (h' : c = d) :
    W (Q.map (eqToHom h ≫ f ≫ eqToHom h')) ↔ W (Q.map f) := by
  subst h h'
  simp

variable [W.RespectsIso]

/-- Two universal arrows out of one object have the same properties. -/
theorem map_mem_of_bijective {x : E} {z z' : E'} {η : x ⟶ R.obj z} {η' : x ⟶ R.obj z'}
    (h : ∀ w : E', Function.Bijective fun g : z ⟶ w => η ≫ R.map g)
    (h' : ∀ w : E', Function.Bijective fun g : z' ⟶ w => η' ≫ R.map g) (hη : W (Q.map η)) :
    W (Q.map η') := by
  obtain ⟨f, hf⟩ := (h' z).2 η
  obtain ⟨g, rfl⟩ := (h z').2 η'
  have hf : η ≫ R.map g ≫ R.map f = η := (Category.assoc _ _ _).symm.trans hf
  have hgf : g ≫ f = 𝟙 z := (h z).1 (by simpa using hf)
  have hfg : f ≫ g = 𝟙 z' := (h' z').1 (by simp [reassoc_of% hf])
  have : IsIso g := ⟨f, hgf, hfg⟩
  rw [Functor.map_comp, W.cancel_right_of_respectsIso]
  exact hη

/-- **Classical prestacks.**  A map of classical prestacks over `D` is affine with base changes in
the property `W` of arrows of `D` exactly when every object of the target has a universal arrow to
the map, over an arrow with that property. -/
theorem isAffineMorphismWith_nerveMap_iff (hQ : leftFibrations (nerveMap Q))
    (hR : leftFibrations (nerveMap R ≫ nerveMap Q)) :
    IsAffineMorphismWith (nerveMap Q) {e | W (show ComposableArrows D 1 from e).hom}
        (nerveMap R) ↔
      ∀ x : E, ∃ (z : E') (η : x ⟶ R.obj z), W (Q.map η) ∧
        ∀ w : E', Function.Bijective fun g : z ⟶ w => η ≫ R.map g := by
  have hW (x : E) (c : (pointFibreProduct (nerveMap R) (nerveEquiv.symm x) : SSet.{u + 1}) _⦋0⦌) :
      (nerveMap Q).app _ (pointFibreProduct.edge c) ∈
          {e | W (show ComposableArrows D 1 from e).hom} ↔ W (Q.map (fibreArrow c)) := by
    let e : ComposableArrows E 1 := pointFibreProduct.edge c
    have hs : x = e.left := (congrArg nerveEquiv (slicePointEdge c.1.2).src_eq).symm
    have ht : e.right = R.obj (nerveEquiv c.1.1) :=
      congrArg nerveEquiv ((slicePointEdge c.1.2).ofEq rfl c.2.symm).tgt_eq
    exact (map_eqToHom_iff Q W hs e.hom ht).symm
  constructor
  · intro h x
    obtain ⟨c, hc, hS⟩ := h.exists_initial (nerveEquiv.symm x)
    exact ⟨_, fibreArrow c, (hW x c).1 hS, bijective_fibreArrow hc⟩
  · refine fun h => ⟨inferInstance, hQ, hR, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨c, hc⟩ := (FurtherTheory.AffineMorphism.isAffineMorphism_nerveMap_iff R).2
      (fun x => (h x).imp fun z hz => hz.imp fun η hη => hη.2) (nerveEquiv.symm x)
    obtain ⟨z, η, hη, hz⟩ := h x
    exact ⟨c, hc, (hW x c).2 (map_mem_of_bijective Q W hz (bijective_fibreArrow hc) hη)⟩

end Nerve

section Elements

variable {C : Type (u + 1)} [Category.{u} C] {G : Cᵒᵖ ⥤ Type u}

/-- A chain of elements is determined by its first element and the chain below it. -/
theorem elements_functor_ext {m : ℕ} {s s' : Fin (m + 1) ⥤ G.Elements}
    (h : s ⋙ CategoryOfElements.π G = s' ⋙ CategoryOfElements.π G)
    (h₀ : s.obj 0 = s'.obj 0) : s = s' := by
  have key {x x' y y' : G.Elements} (f : x ⟶ y) (f' : x' ⟶ y') (hx : x = x') (hy : y.1 = y'.1)
      (hf : HEq f.1 f'.1) : y = y' := by
    subst hx
    obtain ⟨b, t⟩ := y
    obtain ⟨b', t'⟩ := y'
    obtain rfl : b = b' := hy
    have ht : t = t' := f.2.symm.trans
      ((congrArg (fun m : x.1 ⟶ b => G.map m x.2) (eq_of_heq hf)).trans f'.2)
    subst ht
    rfl
  have hobj (k : Fin (m + 1)) : s.obj k = s'.obj k := by
    have hm : HEq ((s ⋙ CategoryOfElements.π G).map (homOfLE (Fin.zero_le k)))
        ((s' ⋙ CategoryOfElements.π G).map (homOfLE (Fin.zero_le k))) := by rw [h]
    exact key (s.map (homOfLE (Fin.zero_le k))) (s'.map (homOfLE (Fin.zero_le k))) h₀
      (Functor.congr_obj h k) hm
  refine CategoryTheory.Functor.ext hobj fun k l f => Subtype.ext ?_
  refine (Functor.congr_hom h f).trans (Eq.symm ?_)
  change (CategoryOfElements.π G).map
    (eqToHom (hobj k) ≫ s'.map f ≫ eqToHom (hobj l).symm) = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] <;> rfl

/-- A chain lifts to a chain of elements with a given start. -/
theorem elements_functor_exists {n : ℕ} (T : Fin (n + 1) ⥤ Cᵒᵖ) (v : G.Elements)
    (h : v.1 = T.obj 0) :
    ∃ s : Fin (n + 1) ⥤ G.Elements, s ⋙ CategoryOfElements.π G = T ∧ s.obj 0 = v := by
  obtain ⟨a, t⟩ := v
  obtain rfl : a = T.obj 0 := h
  refine ⟨{
    obj := fun k => G.elementsMk (T.obj k) (G.map (T.map (homOfLE (Fin.zero_le k))) t)
    map := fun {k l} f => ⟨T.map f,
      (Functor.map_comp_apply G (T.map (homOfLE (Fin.zero_le k))) (T.map f) t).symm.trans
        (congrArg (fun m : T.obj 0 ⟶ T.obj l => G.map m t)
          (T.map_comp (homOfLE (Fin.zero_le k)) f).symm)⟩
    map_id := fun k => Subtype.ext (T.map_id k)
    map_comp := fun f g => Subtype.ext (T.map_comp f g) }, rfl,
    congrArg (G.elementsMk (T.obj 0)) ?_⟩
  exact (congrArg (fun m : T.obj 0 ⟶ T.obj 0 => G.map m t) (T.map_id 0)).trans
    (congrArg (fun m : G.obj (T.obj 0) ⟶ G.obj (T.obj 0) => m t) (G.map_id (T.obj 0)))

/-- Two maps to the nerve of the elements that agree below agree on a simplex if they agree on its
first vertex. -/
theorem elements_map_ext {A : SSet.{u + 1}} {a b : A ⟶ nerve G.Elements}
    (h : a ≫ nerveMap (CategoryOfElements.π G) = b ≫ nerveMap (CategoryOfElements.π G))
    {m : SimplexCategory} (x : A.obj (op m))
    (h₀ : a.app (op ⦋0⦌) (A.map (SimplexCategory.const ⦋0⦌ m 0).op x) =
      b.app (op ⦋0⦌) (A.map (SimplexCategory.const ⦋0⦌ m 0).op x)) :
    a.app (op m) x = b.app (op m) x := by
  refine elements_functor_ext (G := G) (m := m.len) ?_ ?_
  · exact congrArg (fun f : A ⟶ nerve Cᵒᵖ => f.app (op m) x) h
  · exact congrArg nerveEquiv
      ((NatTrans.naturality_apply a (SimplexCategory.const ⦋0⦌ m 0).op x).symm.trans
        (h₀.trans (NatTrans.naturality_apply b (SimplexCategory.const ⦋0⦌ m 0).op x)))

/-- Two maps to the nerve of the elements that agree below agree on the end of an edge if they
agree on its start. -/
theorem elements_map_ext_end {A : SSet.{u + 1}} {a b : A ⟶ nerve G.Elements}
    (h : a ≫ nerveMap (CategoryOfElements.π G) = b ≫ nerveMap (CategoryOfElements.π G))
    (e : A _⦋1⦌) {x y : A _⦋0⦌} (hx : A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = x)
    (hy : A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = y)
    (h₀ : a.app (op ⦋0⦌) x = b.app (op ⦋0⦌) x) : a.app (op ⦋0⦌) y = b.app (op ⦋0⦌) y := by
  subst hx hy
  have he : a.app (op ⦋1⦌) e = b.app (op ⦋1⦌) e := elements_map_ext h (m := ⦋1⦌) e h₀
  have ha := NatTrans.naturality_apply a (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e
  have hb := NatTrans.naturality_apply b (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e
  exact ha.trans ((congrArg (fun z => (nerve G.Elements).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op z) he).trans hb.symm)

set_option maxHeartbeats 2000000 in
/-- Left horns lift to the nerve of the elements. -/
theorem hasLiftingProperty_horn_π (G : Cᵒᵖ ⥤ Type u) {n : ℕ} (i : Fin (n + 1))
    (hi : i < Fin.last n) :
    HasLiftingProperty (SSet.horn.{u + 1} n i).ι (nerveMap (CategoryOfElements.π G)) := by
  constructor
  intro σ τ sq
  have mem {m : ℕ} (x : (Δ[n] : SSet.{u + 1}) _⦋m⦌) (k : Fin (n + 1)) (hk : k ≠ i)
      (hx : ∀ t, (stdSimplex.objEquiv x).toOrderHom t ≠ k) :
      x ∈ (SSet.horn.{u + 1} n i).obj (op ⦋m⦌) := by
    change Set.range (stdSimplex.objEquiv x).toOrderHom ∪ {i} ≠ Set.univ
    intro h
    rcases (Set.ext_iff.1 h k).2 (Set.mem_univ k) with ⟨t, ht⟩ | h'
    · exact hx t ht
    · exact hk h'
  let vtx (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
      (SSet.horn.{u + 1} n i : SSet.{u + 1}) _⦋0⦌ :=
    ⟨stdSimplex.objMk ⟨fun _ => j, monotone_const⟩, mem _ (Fin.last n) hi.ne' fun _ => hj⟩
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := ((Fin.zero_le i).trans_lt hi).ne
  let v₀ := vtx 0 h0
  let c : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  have hv₀ {X : SSet.{u + 1}} (f : Δ[n] ⟶ X) :
      f.app (op ⦋0⦌) v₀.1 = X.map c.op (SSet.yonedaEquiv f) := by
    have hc : v₀.1 = (Δ[n] : SSet.{u + 1}).map c.op (SSet.yonedaEquiv (𝟙 Δ[n])) :=
      stdSimplex.obj₀Equiv.injective rfl
    exact (congrArg (fun x => f.app (op ⦋0⦌) x) hc).trans
      (NatTrans.naturality_apply f c.op (SSet.yonedaEquiv (𝟙 Δ[n])))
  have hw : (nerveMap (CategoryOfElements.π G)).app (op ⦋0⦌) (σ.app (op ⦋0⦌) v₀) =
      τ.app (op ⦋0⦌) v₀.1 :=
    congrArg (fun f : (SSet.horn.{u + 1} n i : SSet.{u + 1}) ⟶ nerve Cᵒᵖ =>
      f.app (op ⦋0⦌) v₀) sq.w
  obtain ⟨s, hs, hs₀⟩ : ∃ s : (nerve G.Elements) _⦋n⦌,
      (nerveMap (CategoryOfElements.π G)).app (op ⦋n⦌) s = SSet.yonedaEquiv τ ∧
        (nerve G.Elements).map c.op s = σ.app (op ⦋0⦌) v₀ := by
    obtain ⟨s, h, h'⟩ := elements_functor_exists (G := G) (n := n) (SSet.yonedaEquiv τ)
      (nerveEquiv (σ.app (op ⦋0⦌) v₀)) (congrArg nerveEquiv (hw.trans (hv₀ τ)))
    exact ⟨s, h, nerveEquiv.injective h'⟩
  obtain ⟨l, hls⟩ : ∃ l : Δ[n] ⟶ nerve G.Elements, SSet.yonedaEquiv l = s :=
    ⟨SSet.yonedaEquiv.symm s, Equiv.apply_symm_apply SSet.yonedaEquiv s⟩
  have hl : l ≫ nerveMap (CategoryOfElements.π G) = τ :=
    SSet.yonedaEquiv.injective ((congrArg
      (fun x => (nerveMap (CategoryOfElements.π G)).app (op ⦋n⦌) x) hls).trans hs)
  let b : (SSet.horn.{u + 1} n i : SSet.{u + 1}) ⟶ nerve G.Elements :=
    (SSet.horn.{u + 1} n i).ι ≫ l
  have hp : σ ≫ nerveMap (CategoryOfElements.π G) = b ≫ nerveMap (CategoryOfElements.π G) :=
    sq.w.trans ((congrArg (fun f => (SSet.horn.{u + 1} n i).ι ≫ f) hl.symm).trans
      (Category.assoc _ _ _).symm)
  have hb₀ : σ.app (op ⦋0⦌) v₀ = b.app (op ⦋0⦌) v₀ :=
    hs₀.symm.trans ((congrArg (fun x => (nerve G.Elements).map c.op x) hls).symm.trans
      (hv₀ l).symm)
  have push (x y : (SSet.horn.{u + 1} n i : SSet.{u + 1}) _⦋0⦌)
      (hxy : stdSimplex.obj₀Equiv x.1 ≤ stdSimplex.obj₀Equiv y.1) (k : Fin (n + 1)) (hk : k ≠ i)
      (hkx : stdSimplex.obj₀Equiv x.1 ≠ k) (hky : stdSimplex.obj₀Equiv y.1 ≠ k)
      (h : σ.app (op ⦋0⦌) x = b.app (op ⦋0⦌) x) : σ.app (op ⦋0⦌) y = b.app (op ⦋0⦌) y := by
    have hm : Monotone (![stdSimplex.obj₀Equiv x.1, stdSimplex.obj₀Equiv y.1] :
        Fin 2 → Fin (n + 1)) := by
      rw [Fin.monotone_iff_le_succ]
      intro t
      obtain rfl : t = 0 := Subsingleton.elim _ _
      exact hxy
    let e : (SSet.horn.{u + 1} n i : SSet.{u + 1}) _⦋1⦌ :=
      ⟨stdSimplex.objMk ⟨![stdSimplex.obj₀Equiv x.1, stdSimplex.obj₀Equiv y.1], hm⟩,
        mem _ k hk (Fin.forall_fin_two.2 ⟨hkx, hky⟩)⟩
    have h₀ : (SSet.horn.{u + 1} n i : SSet.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = x :=
      Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)
    have h₁ : (SSet.horn.{u + 1} n i : SSet.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = y :=
      Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)
    exact elements_map_ext_end hp e h₀ h₁ h
  have hvert (x : (SSet.horn.{u + 1} n i : SSet.{u + 1}) _⦋0⦌) :
      σ.app (op ⦋0⦌) x = b.app (op ⦋0⦌) x := by
    have hx : Set.range (stdSimplex.objEquiv x.1).toOrderHom ∪ {i} ≠ Set.univ := x.2
    obtain ⟨k, hk⟩ : ∃ k, ¬ k ∈ Set.range (stdSimplex.objEquiv x.1).toOrderHom ∪ {i} :=
      not_forall.1 fun h => hx (Set.eq_univ_of_forall h)
    have hki : k ≠ i := fun h => hk (Or.inr h)
    have hkx : stdSimplex.obj₀Equiv x.1 ≠ k := fun h => hk (Or.inl ⟨0, h⟩)
    rcases lt_or_ge (stdSimplex.obj₀Equiv x.1) i with h | h
    · exact push v₀ x (Fin.zero_le _) (Fin.last n) hi.ne' h0 (h.trans hi).ne hb₀
    · exact push (vtx i hi.ne) x h k hki hki.symm hkx
        (push v₀ (vtx i hi.ne) (Fin.zero_le _) (Fin.last n) hi.ne' h0 hi.ne hb₀)
  refine CommSq.HasLift.mk' ⟨l, ?_, hl⟩
  ext m x
  exact (elements_map_ext hp (m := m.unop) x (hvert _)).symm

/-- The elements of a presheaf of sets form a prestack. -/
theorem leftFibrations_nerveMap_π (G : Cᵒᵖ ⥤ Type u) :
    leftFibrations (nerveMap (CategoryOfElements.π G)) := by
  intro _ _ f hf
  first
    | simp only [leftHornInclusions, MorphismProperty.iSup_iff] at hf
      obtain ⟨n, ⟨i⟩⟩ := hf
      first
        | exact hasLiftingProperty_horn_π G _ (Fin.castSucc_lt_last _)
        | exact hasLiftingProperty_horn_π G _ i.2
    | cases hf
      first
        | exact hasLiftingProperty_horn_π G _ (Fin.castSucc_lt_last _)
        | exact hasLiftingProperty_horn_π G _ (lt_of_le_of_ne (Fin.le_last _) (by assumption))
        | exact hasLiftingProperty_horn_π G _ (by assumption)

end Elements

section Presheaf

variable {C : Type (u + 1)} [Category.{u} C] {F G : Cᵒᵖ ⥤ Type u} (α : F ⟶ G)

/-- An arrow from an element of `G` to the image of an element of `F` is universal exactly when it
is a pullback square of representable presheaves over `α`. -/
theorem isPullback_yoneda_iff {a : Cᵒᵖ} {y : G.obj a} {z : F.Elements}
    (η : G.elementsMk a y ⟶ (CategoryOfElements.map α).obj z) :
    IsPullback (CategoryTheory.yonedaEquiv.symm z.2 : yoneda.obj z.1.unop ⟶ F)
        (yoneda.map η.1.unop) α (CategoryTheory.yonedaEquiv.symm y) ↔
      ∀ w : F.Elements,
        Function.Bijective fun g : z ⟶ w => η ≫ (CategoryOfElements.map α).map g := by
  constructor
  · rintro h ⟨d, v⟩
    obtain ⟨-, h₁, h₂⟩ := (Types.isPullback_iff _ _ _ _).1 (h.app d)
    refine ⟨fun g g' hg => ?_, fun k => ?_⟩
    · exact Subtype.ext (Quiver.Hom.unop_inj (h₁ g.1.unop g'.1.unop
        ⟨g.2.trans g'.2.symm, congrArg (fun m => m.1.unop) hg⟩))
    · obtain ⟨g, hg, hg'⟩ := h₂ v k.1.unop k.2.symm
      exact ⟨⟨g.op, hg⟩, Subtype.ext (Quiver.Hom.unop_inj hg')⟩
  · intro h
    refine IsPullback.of_forall_isPullback_app fun d =>
      (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · ext g
      exact (NatTrans.naturality_apply α (Quiver.Hom.op g) z.2).trans
        ((congrArg (G.map (Quiver.Hom.op g)) η.2.symm).trans
          (Functor.map_comp_apply G η.1 (Quiver.Hom.op g) y).symm)
    · rintro g g' ⟨hg, hg'⟩
      have := (h ⟨d, F.map g.op z.2⟩).1 (a₁ := ⟨g.op, rfl⟩) (a₂ := ⟨g'.op, hg.symm⟩)
        (Subtype.ext (Quiver.Hom.unop_inj hg'))
      exact Quiver.Hom.op_inj (congrArg Subtype.val this)
    · intro v m hm
      obtain ⟨g, hg⟩ := (h ⟨d, v⟩).2 ⟨m.op, hm.symm⟩
      exact ⟨g.1.unop, g.2, congrArg (fun k => k.1.unop) hg⟩

/-- **Presheaves of sets.**  A map of presheaves is affine with base changes in `P` exactly when it
is representable and its base changes to representable presheaves have the property `P`, in the
sense of Mathlib. -/
theorem isAffineMorphismWith_presheaf_iff (P : MorphismProperty C) [P.RespectsIso] :
    IsAffineMorphismWith (nerveMap (CategoryOfElements.π G))
        {e | P (show ComposableArrows Cᵒᵖ 1 from e).hom.unop}
        (nerveMap (CategoryOfElements.map α)) ↔ P.presheaf α := by
  refine (isAffineMorphismWith_nerveMap_iff (R := CategoryOfElements.map α)
    (CategoryOfElements.π G) P.op (leftFibrations_nerveMap_π G)
    (leftFibrations_nerveMap_π F)).trans
    ⟨fun h => MorphismProperty.relative.of_exists fun a g => ?_, fun h => ?_⟩
  · obtain ⟨z, η, hη, hz⟩ := h (G.elementsMk (op a) (CategoryTheory.yonedaEquiv g))
    have := (isPullback_yoneda_iff α η).2 hz
    rw [Equiv.symm_apply_apply] at this
    exact ⟨_, _, _, this, hη⟩
  · rintro ⟨a, y⟩
    let g : yoneda.obj a.unop ⟶ G := CategoryTheory.yonedaEquiv.symm y
    have hg := h.rep.isPullback g
    let z : F.Elements :=
      F.elementsMk (op (h.rep.pullback g)) (CategoryTheory.yonedaEquiv (h.rep.fst g))
    let η : G.elementsMk a y ⟶ (CategoryOfElements.map α).obj z := ⟨(h.rep.snd g).op,
      ((congrArg (G.map _) (Equiv.apply_symm_apply _ y).symm).trans
        (yonedaEquiv_naturality g _)).trans
          ((congrArg CategoryTheory.yonedaEquiv hg.w.symm).trans (yonedaEquiv_comp _ α))⟩
    refine ⟨z, η, h.property_snd g, (isPullback_yoneda_iff α η).1 ?_⟩
    rwa [Equiv.symm_apply_apply]

end Presheaf

end DerivedGeometry

end
