/-
The linear bijection between the 2-morphisms of the two presentations of Rouquier's algebra.
-/
import Canon.Bridge.Proofs.KacMoody.RouquierRelationsBack
import Canon.Bicategory.Presented.Graded

/-!
# The 2-morphisms of the two presentations of Rouquier's 2-Kac–Moody algebra

For a homomorphism of weights `π` that respects roots and coroots and for degrees of generators
that agree, the space of 2-arrows of degree `n` over `y` of the slice presentation is the space
of 2-morphisms of degree `n` over `π y` of `KacMoody.A`
(`KacMoody.RouquierBridge.homEquiv`).
-/

universe u v v' w

noncomputable section

namespace KacMoody.RouquierBridge

open PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum SignedIndex TwoPresentation
  GradedTwoQuiver)

variable {I : Type u} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {k : Type w} [CommRing k]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C Y}
  {deg : Y → Canon.TwoKacMoody.Generator I → ℤ}
  {α : I → X} {h : I → X →+ ℤ} {π : Y →+ X} {Q : I → I → MvPolynomial (Fin 2) k}
  {gdeg : Gen I X (InvGen h) → ℤ}

variable (hroot : ∀ i, π (R.root i) = α i) (hco : ∀ i y, h i (π y) = R.coroot i y)
  (hQ0 : ∀ i, Q i i = 0) (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)
  (hdeg : ∀ y G, Gen.reg (invReg h) G = π y → deg y (toGenerator h G) = gdeg G)

include hroot hco in
/-- Translating a combination of diagrams of slices to layers and back changes it by a
relation. -/
theorem toOther_ofOther_congr {y : Y} {s t : List (SignedIndex I)}
    {m : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k}
    (hm : m ∈ (Canon.TwoKacMoody.quiver R deg).diagrams k s t) :
    toOther k R deg h (ofOther k R deg α h (π y) m) - m ∈
      (Canon.TwoKacMoody.presentation R deg Q).relations y s t := by
  rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single] at hm
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨p, hp, rfl⟩ := hm
    induction p using FreeMonoid.recOn generalizing s with
    | one => simp [← MonoidAlgebra.one_def]
    | of_mul l p ihp =>
      obtain ⟨rfl, h2⟩ : s = l.source ∧ _ := hp
      have e : (MonoidAlgebra.single (FreeMonoid.of l * p) 1 :
          (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k) =
          (Canon.TwoKacMoody.quiver R deg).slice k l.left l.gen l.right *
            MonoidAlgebra.single p 1 := by
        simp [GradedTwoQuiver.slice]
      beta_reduce at ihp ⊢
      rw [e, map_mul, map_mul]
      obtain ⟨u, g, v⟩ := l
      set A := toOther k R deg h (ofOther k R deg α h (π y)
        ((Canon.TwoKacMoody.quiver R deg).slice k u g v)) with hAdef
      set P := toOther k R deg h (ofOther k R deg α h (π y) (MonoidAlgebra.single p 1))
      have hgen : A - (Canon.TwoKacMoody.quiver R deg).slice k u g v ∈
          (Canon.TwoKacMoody.presentation R deg Q).relations y
            (u ++ g.source ++ v) (u ++ g.target ++ v) := by
        have hcore : toOther k R deg h (ofGenerator k h
              (wordAct (act α) (v.map toLetter) (π y)) g) -
            (Canon.TwoKacMoody.quiver R deg).slice k [] g [] ∈
              (Canon.TwoKacMoody.presentation R deg Q).relations
                (y + (Canon.TwoKacMoody.quiver R deg).pathWeight v) g.source g.target := by
          rw [wordAct_map_toLetter (R := R) (deg := deg) hroot]
          generalize y + (Canon.TwoKacMoody.quiver R deg).pathWeight v = y'
          cases g with
          | cupInv i n =>
            rw [ofGenerator]
            split_ifs with hn
            · simp [phi, toGenerator, Gen.extra]
            · rw [map_zero, zero_sub, Submodule.neg_mem_iff]
              refine TwoPresentation.Congr.of_relation
                (S := Canon.TwoKacMoody.presentation R deg Q)
                (Canon.TwoKacMoody.Relation.cupInvOutside (R := R) (deg := deg) (Q := Q) y' i n ?_)
              have := hco i y'
              omega
          | capInv i n =>
            rw [ofGenerator]
            split_ifs with hn
            · simp [chi, toGenerator, Gen.extra]
            · rw [map_zero, zero_sub, Submodule.neg_mem_iff]
              refine TwoPresentation.Congr.of_relation
                (S := Canon.TwoKacMoody.presentation R deg Q)
                (Canon.TwoKacMoody.Relation.capInvOutside (R := R) (deg := deg) (Q := Q) y' i n ?_)
              have := hco i y'
              omega
          | _ => simp [ofGenerator, toGenerator, Gen.dot, Gen.cross, Gen.unit, Gen.counit, psi,
              Gen.extra]
        have := TwoPresentation.whisker_mem_relations
          (S := Canon.TwoKacMoody.presentation R deg Q) u v rfl hcore
        simpa [hAdef, toOther_whisk, map_sub, GradedTwoQuiver.whisker_slice,
            Function.comp_def] using this
      have hA : A ∈ (Canon.TwoKacMoody.quiver R deg).diagrams k (u ++ g.source ++ v)
          (u ++ g.target ++ v) := by
        have := toOther_mem_diagrams (R := R) (deg := deg)
          (ofOther_mem_cells (R := R) (deg := deg) (α := α) (h := h) (π y)
            (GradedTwoQuiver.slice_mem_diagrams (k := k)
              (Q := Canon.TwoKacMoody.quiver R deg) u g v))
        simpa [hAdef, Function.comp_def] using this
      rw [show A * P - (Canon.TwoKacMoody.quiver R deg).slice k u g v * MonoidAlgebra.single p 1 =
        A * (P - MonoidAlgebra.single p 1) +
          (A - (Canon.TwoKacMoody.quiver R deg).slice k u g v) * MonoidAlgebra.single p 1 by
        rw [mul_sub, sub_mul]; abel]
      refine add_mem (TwoPresentation.mul_mem_relations_left hA (ihp h2))
        (TwoPresentation.mul_mem_relations_right hgen ?_)
      rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single]
      exact Submodule.subset_span ⟨p, h2, rfl⟩
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add, map_add, add_sub_add_comm]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ c ih

include hroot hdeg in
/-- A diagram of layers translates to a diagram of slices of the same degree. -/
theorem diagramDegree_toSlice {y : Y} {s t : List (Letter I)}
    {d : List (Layer (Letter I) (Gen I X (InvGen h)))}
    (hd : IsDiag (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (π y) s t d) :
    GradedTwoQuiver.diagramDegree y (d.map (toSlice R deg h)) = layersDeg gdeg d := by
  induction d generalizing s with
  | nil => simp [GradedTwoQuiver.diagramDegree]
  | cons l d ih =>
    have h1 : Gen.reg (invReg h) l.2.1 =
        π (y + (Canon.TwoKacMoody.quiver R deg).pathWeight (l.2.2.map toSigned)) := by
      rw [hd.1, wordAct_eq (R := R) (deg := deg) hroot]
    have h2 := ih hd.2.2.2
    simp only [GradedTwoQuiver.diagramDegree, List.map_cons, List.sum_cons, layersDeg_cons,
      GradedTwoQuiver.Slice.degree] at h2 ⊢
    rw [h2, ← hdeg _ _ h1]
    rfl

include hroot hdeg in
/-- The component of degree `n` of a combination of diagrams of layers translates to a
combination of diagrams of slices of degree `n`. -/
theorem toOther_proj_mem_homogeneous {y : Y} {s t : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (π y) s t) (n : ℤ) :
    toOther k R deg h (proj k gdeg n m) ∈
      (Canon.TwoKacMoody.quiver R deg).homogeneousDiagrams k y (s.map toSigned) (t.map toSigned)
        n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [proj_of_mem (prod_mem_homogeneousPart d)]
    split_ifs with hn
    · rw [toOther_prod, GradedTwoQuiver.homogeneousDiagrams,
        MonoidAlgebra.supported_eq_span_single]
      refine Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩
      · simpa using toSlice_isDiagram (R := R) (deg := deg) hd
      · rw [FreeMonoid.toList_ofList, diagramDegree_toSlice hroot hdeg hd, hn]
    · simp
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add, map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ih

include hroot hdeg in
/-- A combination of diagrams of slices of degree `n` translates to a combination of layers of
degree `n`. -/
theorem ofOther_mem_homogeneousPart {y : Y} {s t : List (SignedIndex I)} {n : ℤ}
    {m : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k}
    (hm : m ∈ (Canon.TwoKacMoody.quiver R deg).homogeneousDiagrams k y s t n) :
    ofOther k R deg α h (π y) m ∈ PreCell.homogeneousPart k gdeg n := by
  rw [GradedTwoQuiver.homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single] at hm
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨p, ⟨-, rfl⟩, rfl⟩ := hm
    induction p using FreeMonoid.recOn with
    | one =>
      simp [← MonoidAlgebra.one_def, GradedTwoQuiver.diagramDegree, one_mem_homogeneousPart]
    | of_mul l p ihp =>
      have e : (MonoidAlgebra.single (FreeMonoid.of l * p) 1 :
          (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k) =
          (Canon.TwoKacMoody.quiver R deg).slice k l.left l.gen l.right *
            MonoidAlgebra.single p 1 := by
        simp [GradedTwoQuiver.slice]
      beta_reduce at ihp ⊢
      rw [e, map_mul (ofOther k R deg α h (π y)), ofOther_slice]
      have hl : GradedTwoQuiver.diagramDegree y (FreeMonoid.toList (FreeMonoid.of l * p)) =
          l.degree y + GradedTwoQuiver.diagramDegree y (FreeMonoid.toList p) := by
        simp [GradedTwoQuiver.diagramDegree]
      rw [hl]
      refine mul_mem_homogeneousPart (whisk_mem_homogeneousPart _ _ ?_) ihp
      rw [wordAct_map_toLetter (R := R) (deg := deg) hroot]
      rcases ofGenerator_eq (k := k) (h := h) l.gen
          (π (y + (Canon.TwoKacMoody.quiver R deg).pathWeight l.right)) with e
              | ⟨G, e, hG, -, -, hgen⟩
      · rw [e]
        exact zero_mem _
      · rw [e]
        refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_
        rw [← hdeg _ _ hG, hgen]
        rfl
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

variable (y : Y) (s t : List (SignedIndex I)) (n : ℤ)

/-- The translation of the 2-arrows of degree `n` of the slice presentation to 2-morphisms of
`KacMoody.A`. -/
def homMap : (Canon.TwoKacMoody.presentation R deg Q).TwoHom y s t n
    →ₗ[k] Hom₂.degree (k := k) (act := act α) (reg := Gen.reg (invReg h))
      (dom := Gen.dom (invDom h)) (cod := Gen.cod (invCod h)) gdeg
      (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) (π y) (s.map toLetter)
      (t.map toLetter) n :=
  Submodule.liftQ _
    { toFun := fun m => ⟨Hom₂.mk _ (ofOther k R deg α h (π y) m.1)
          (ofOther_mem_cells _ (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ m.2)),
        Hom₂.mem_degree_iff.2 ⟨_, _, ofOther_mem_homogeneousPart hroot hdeg m.2, rfl⟩⟩
      map_add' := fun m m' => Subtype.ext (Hom₂.mk_congr (map_add _ m.1 m'.1))
      map_smul' := fun c m => Subtype.ext (Hom₂.mk_congr (map_smul _ c m.1)) }
    fun m hm => LinearMap.mem_ker.2 (Subtype.ext (Hom₂.mk_eq_zero_iff.2
      (ofOther_mem_ideal hroot hco hQ0 hQs
        (show m.1 ∈ (Canon.TwoKacMoody.presentation R deg Q).relations y s t from hm))))

/-- The translation of 2-arrows of degree `n` is injective. -/
theorem homMap_injective : Function.Injective (homMap hroot hco hQ0 hQs hdeg y s t n) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  have hi := Hom₂.mk_eq_zero_iff.1 (congrArg Subtype.val hf)
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show m.1 ∈ (Canon.TwoKacMoody.presentation R deg Q).relations y s t
  have h1 := toOther_mem_relations (R := R) (deg := deg) hroot hco hQ0 hQs hi
  rw [map_toSigned_map_toLetter, map_toSigned_map_toLetter] at h1
  have h2 := toOther_ofOther_congr (Q := Q) (y := y) hroot hco
    (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ m.2)
  simpa using sub_mem h1 h2

/-- The translation of 2-arrows of degree `n` is surjective onto the 2-morphisms of degree
`n`. -/
theorem homMap_surjective : Function.Surjective (homMap hroot hco hQ0 hQs hdeg y s t n) := by
  rintro ⟨f, hf⟩
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hf
  have e : proj k gdeg n m = m := by simp [proj_of_mem hmn]
  have ht := toOther_proj_mem_homogeneous (R := R) (deg := deg) hroot hdeg hm n
  rw [e, map_toSigned_map_toLetter, map_toSigned_map_toLetter] at ht
  exact ⟨Submodule.Quotient.mk ⟨_, ht⟩, Subtype.ext (Hom₂.mk_congr (ofOther_toOther hm))⟩

/-- The 2-arrows of degree `n` over `y` of the slice presentation are the 2-morphisms of degree
`n` over `π y` of `KacMoody.A`. -/
def homEquiv : (Canon.TwoKacMoody.presentation R deg Q).TwoHom y s t n ≃ₗ[k]
    Hom₂.degree (k := k) (act := act α) (reg := Gen.reg (invReg h))
      (dom := Gen.dom (invDom h)) (cod := Gen.cod (invCod h)) gdeg
      (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) (π y) (s.map toLetter)
      (t.map toLetter) n :=
  LinearEquiv.ofBijective (homMap hroot hco hQ0 hQs hdeg y s t n)
    ⟨homMap_injective hroot hco hQ0 hQs hdeg y s t n,
      homMap_surjective hroot hco hQ0 hQs hdeg y s t n⟩

/-- The translation respects the identities. -/
theorem homEquiv_idHom :
    (homEquiv hroot hco hQ0 hQs hdeg y s s 0
      ((Canon.TwoKacMoody.presentation R deg Q).idHom y s)).1 =
      Hom₂.one _ (π y) (s.map toLetter) :=
  Hom₂.mk_congr (map_one _)

/-- The translation respects vertical composition. -/
theorem homEquiv_vertical {w : List (SignedIndex I)} {p q : ℤ} (hn : p + q = n)
    (f : (Canon.TwoKacMoody.presentation R deg Q).TwoHom y s w p)
    (g : (Canon.TwoKacMoody.presentation R deg Q).TwoHom y w t q) :
    (homEquiv hroot hco hQ0 hQs hdeg y s t n (TwoPresentation.vertical hn f g)).1 =
      Hom₂.comp (homEquiv hroot hco hQ0 hQs hdeg y s w p f).1
        (homEquiv hroot hco hQ0 hQs hdeg y w t q g).1 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  exact Hom₂.mk_congr (map_mul _ a.1 b.1)

end KacMoody.RouquierBridge
