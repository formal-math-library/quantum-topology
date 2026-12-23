import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Ideal

noncomputable section

universe u

open CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry

variable {X S₀ : Scheme.{u}} {p : X ⟶ S₀}
variable {𝒢 : Over X} [GrpObj 𝒢]
variable {N : X.IdealSheafData} {I : Type u}
variable {k : ℕ} {part : I → Fin k}
variable {S : Over S₀} {frob : S ⟶ S}

/-- Modifications can be inverted: from `P ⇢ P'` off `Z` one gets `P' ⇢ P` off the same `Z`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Scheme.Torsor.IsoOff.nonempty_symm {B : Over X} {E F : Scheme.Torsor 𝒢 B}
    {D : Set B.left} (α : E.IsoOff F D) :
    Nonempty (F.IsoOff E D) := by
  refine ⟨{
    app := fun b hb => (α.app b hb).symm
    natural := fun r b hb hrb u v huv => by
      obtain ⟨a, rfl⟩ := (α.app b hb).surjective u
      have over : (r ≫ a.1) ≫ E.proj = r ≫ b :=
        calc
          (r ≫ a.1) ≫ E.proj = r ≫ a.1 ≫ E.proj := Category.assoc _ _ _
          _ = r ≫ b := by rw [a.2]
      have key : v = α.app (r ≫ b) hrb ⟨r ≫ a.1, over⟩ :=
        Subtype.ext (huv.trans (α.natural r b hb hrb a ⟨r ≫ a.1, over⟩ rfl).symm)
      rw [key, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    equivariant := fun b hb m u v huv => by
      obtain ⟨a, rfl⟩ := (α.app b hb).surjective u
      have over : (m • a.1) ≫ E.proj = b := by
        rw [Hom.smul_def, Category.assoc]
        rw [E.smul_proj, lift_snd_assoc]
        exact a.2
      have key : v = α.app b hb ⟨m • a.1, over⟩ :=
        Subtype.ext (huv.trans (α.equivariant b hb m a ⟨m • a.1, over⟩ rfl).symm)
      rw [key, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }⟩

/-- Enlarging the excluded locus from `Z` to `Z' ⊇ Z` preserves modifications.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Scheme.Torsor.IsoOff.nonempty_mono {B : Over X} {E F : Scheme.Torsor 𝒢 B}
    {D D' : Set B.left} (hD : D ⊆ D') (α : E.IsoOff F D) :
    Nonempty (E.IsoOff F D') := by
  have away : D'ᶜ ⊆ Dᶜ := Set.compl_subset_compl.2 hD
  refine ⟨{
    app := fun b hb => α.app b (hb.trans away)
    natural := fun r b hb hrb u v huv =>
      α.natural r b (hb.trans away) (hrb.trans away) u v huv
    equivariant := fun b hb m u v huv =>
      α.equivariant b (hb.trans away) m u v huv }⟩

/-- The image of any `T ⟶ Y` lies in the complement of `∅`. -/
theorem Scheme.Torsor.IsoOff.range_subset_compl_empty {B T : Over X} (b : T ⟶ B) :
    Set.range b.left ⊆ (∅ : Set B.left)ᶜ := by
  simp only [Set.compl_empty, Set.subset_univ]

/-- On points, a modification off `∅` is postcomposition with its underlying morphism. -/
theorem Scheme.Torsor.IsoOff.app_eq_comp_hom {B : Over X} {E F : Scheme.Torsor 𝒢 B}
    (α : E.IsoOff F ∅) {T : Over X} (b : T ⟶ B)
    (hb : Set.range b.left ⊆ (∅ : Set B.left)ᶜ)
    (u : {u : T ⟶ E.tot // u ≫ E.proj = b}) :
    (α.app b hb u).1 = u.1 ≫ α.hom := by
  obtain ⟨v, rfl⟩ := u
  refine α.natural v E.proj (range_subset_compl_empty _) hb
    ⟨𝟙 _, Category.id_comp _⟩ ⟨v, rfl⟩ ?_
  exact (Category.comp_id v).symm

/-- The underlying morphism of a modification off `∅` commutes with the projections to `Y`. -/
theorem Scheme.Torsor.IsoOff.hom_proj {B : Over X} {E F : Scheme.Torsor 𝒢 B}
    (α : E.IsoOff F ∅) : α.hom ≫ F.proj = E.proj :=
  (α.app E.proj (range_subset_compl_empty _) ⟨𝟙 _, Category.id_comp _⟩).property

/-- For a modification off `∅`, the inverse's morphism is a retraction of its morphism. -/
theorem Scheme.Torsor.IsoOff.hom_symm_hom {B : Over X} {E F : Scheme.Torsor 𝒢 B}
    (α : E.IsoOff F ∅) : α.hom ≫ α.symm.hom = 𝟙 _ := by
  have there := α.symm.app_eq_comp_hom E.proj (range_subset_compl_empty _)
    ⟨α.hom, α.hom_proj⟩
  have back := congrArg Subtype.val
    ((α.app E.proj (range_subset_compl_empty _)).symm_apply_apply
      ⟨𝟙 _, Category.id_comp _⟩)
  exact there.symm.trans back

/-- For a modification off `∅`, the inverse's morphism is a section of its morphism. -/
theorem Scheme.Torsor.IsoOff.symm_hom_hom {B : Over X} {E F : Scheme.Torsor 𝒢 B}
    (α : E.IsoOff F ∅) : α.symm.hom ≫ α.hom = 𝟙 _ := by
  have there := α.app_eq_comp_hom F.proj (range_subset_compl_empty _)
    ⟨α.symm.hom, α.symm.hom_proj⟩
  have back := congrArg Subtype.val
    ((α.app F.proj (range_subset_compl_empty _)).apply_symm_apply
      ⟨𝟙 _, Category.id_comp _⟩)
  exact there.symm.trans back

/-- A block `I_j` without legs gives an empty locus, so that `φ_j` is an isomorphism everywhere.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem legGraphLocus_eq_empty {A B : Scheme.{u}} (x : I → (A ⟶ B)) (m : Fin k)
    (hm : ∀ l, part l ≠ m) : legGraphLocus part x m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro b hb
  rcases Set.mem_iUnion₂.mp hb with ⟨l, hl, _⟩
  exact hm l hl

/-- The locus attached to the block `I_{part i}` contains the graph of the leg `x_i`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem range_leg_subset_legGraphLocus {A B : Scheme.{u}} (x : I → (A ⟶ B)) (l : I) :
    Set.range (x l) ⊆ legGraphLocus part x (part l) := by
  intro b hb
  refine Set.mem_iUnion₂.mpr ?_
  exact ⟨l, rfl, hb⟩

/-- Composing the characteristic morphism with `X ∖ N ⊆ X` gives the graph of the leg followed by
the projection to `X`.
Catalogue: nt-not-legs-and-characteristic-morphism-of-a-chtouca. -/
theorem HeckeChain.charMorphism_ι (H : HeckeChain p 𝒢 N part S) (l : I) :
    H.charMorphism l ≫ Scheme.Opens.ι N.support.compl =
      H.leg l ≫ pullback.snd S.hom p :=
  IsOpenImmersion.lift_fac _ _ _

/-- Each leg `x_i : S → X ∖ N` is a morphism over `𝔽_q`: followed by `X → Spec 𝔽_q` it is the
structure morphism of `S`.
Catalogue: nt-not-legs-and-characteristic-morphism-of-a-chtouca. -/
theorem HeckeChain.charMorphism_comp (H : HeckeChain p 𝒢 N part S) (l : I) :
    H.charMorphism l ≫ Scheme.Opens.ι N.support.compl ≫ p = S.hom := by
  rw [← Category.assoc, H.charMorphism_ι l]
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, H.leg_fst l]
  exact Category.id_comp _

/-- Changing the level structure by `G(𝒪_N)` keeps the legs, i.e. `p_{N,I}` is invariant under
`G(𝒪_N)`.
Catalogue: nt-not-legs-and-characteristic-morphism-of-a-chtouca. -/
theorem Chtouca.charMorphism_smul
    (m : Over.mk N.subschemeι ⟶ 𝒢) (d : Chtouca p 𝒢 N part S frob) :
    (m • d).charMorphism = d.charMorphism :=
  rfl

/-- The datum `σ` defines an arrow `(G_k, ψ_k) ⟶ (G₀, ψ₀)` in `Bun_{𝒢,N}` whose base is the
Frobenius of `S`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.exists_bunWithLevel_hom (d : Chtouca p 𝒢 N part S frob) :
    ∃ a : (⟨⟨S, d.G (Fin.last k)⟩, d.triv _, d.triv_proj _⟩ : Bun.WithLevel p 𝒢 N) ⟶
      ⟨⟨S, d.G 0⟩, d.triv 0, d.triv_proj 0⟩, Bun.Hom.base a.1 = frob := by
  refine ⟨⟨d.σ, ?_⟩, d.σ_base⟩
  rw [d.σ_base]
  exact d.σ_triv

/-- The case `k = 0`: the set of legs is empty, and what remains of a chtouca is an object
`(G₀, ψ₀)` of `Bun_{𝒢,N}` together with an endomorphism above Frobenius, that is, a descent datum
`τG₀ ≅ G₀` to `𝔽_q`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.isEmpty_and_descent_of_zero
    {part : I → Fin 0} (d : Chtouca p 𝒢 N part S frob) :
    IsEmpty I ∧
      ∃ a : (⟨⟨S, d.G 0⟩, d.triv 0, d.triv_proj 0⟩ : Bun.WithLevel p 𝒢 N) ⟶
        ⟨⟨S, d.G 0⟩, d.triv 0, d.triv_proj 0⟩, Bun.Hom.base a.1 = frob :=
  ⟨⟨fun l => (part l).elim0⟩, d.exists_bunWithLevel_hom⟩

/-- Whether a chtouca lies in `Cht^{≤µ}` is decided by its first torsor `G₀`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.mem_truncation_iff_of_G_zero
    (U : Set (Bun p 𝒢)) {d e : Chtouca p 𝒢 N part S frob} (hG : d.G 0 = e.G 0) :
    d ∈ Chtouca.truncation U ↔ e ∈ Chtouca.truncation U := by
  simp only [Chtouca.truncation, Set.mem_ofPred_eq]
  rw [hG]

/-- Truncating by all of `Bun_𝒢` imposes no condition.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.truncation_univ :
    (Chtouca.truncation Set.univ :
      Set (Chtouca p 𝒢 N part S frob)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr ?_
  exact fun _ => trivial

/-- Given fixed legs, torsors, modifications and `σ`, a chtouca is determined by its level
structures.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.mk_triv_congr (d : Chtouca p 𝒢 N part S frob)
    {t t' : ∀ i, Over.mk N.subschemeι ⊗ (Over.pullback p).obj S ⟶ (d.G i).tot}
    (ht : t = t')
    (hp : ∀ i, t i ≫ (d.G i).proj = snd _ _)
    (hp' : ∀ i, t' i ≫ (d.G i).proj = snd _ _)
    (hφ : ∀ i hi, ((d.φ i).app (snd _ _) hi ⟨t i.castSucc, hp _⟩).1 = t i.succ)
    (hφ' : ∀ i hi, ((d.φ i).app (snd _ _) hi ⟨t' i.castSucc, hp' _⟩).1 = t' i.succ)
    (hσ : t (Fin.last k) ≫ d.σ.tot = (_ ◁ (Over.pullback p).map frob) ≫ t 0)
    (hσ' : t' (Fin.last k) ≫ d.σ.tot = (_ ◁ (Over.pullback p).map frob) ≫ t' 0) :
    Chtouca.mk ⟨d.leg, d.leg_fst, d.leg_mem, d.G, t, hp, d.φ, hφ⟩ d.σ d.σ_base hσ =
      Chtouca.mk ⟨d.leg, d.leg_fst, d.leg_mem, d.G, t', hp', d.φ, hφ'⟩
        d.σ d.σ_base hσ' := by
  subst ht
  rfl

/-- The Hecke chain underlying an `ω = 0` chtouca is bounded by `ω = 0`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.BoundZero.isBoundZero (d : Chtouca.BoundZero p 𝒢 N part S frob) :
    d.toHeckeChain.IsBoundZero :=
  fun i => ⟨d.ext i, d.ext_app i⟩

/-- Proposition 2.6 d), on legs: starting from `x ∈ (X ∖ N)^I(S)` and a Frobenius-fixed point of
`Bun_{𝒢,N}(S)`, the associated `ω = 0` chtouca has `x` as its legs.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Bun.WithLevel.FrobeniusFixed.legs_toChtouca
    (Q : Bun.WithLevel.FrobeniusFixed p 𝒢 N S frob) (y : LegsOffLevel p N S I) :
    (Q.toChtouca (part := part) y).legs = y := by
  refine Subtype.ext (funext fun l => ?_)
  refine (cancel_mono (Scheme.Opens.ι N.support.compl)).mp ?_
  refine (IsOpenImmersion.lift_fac _ _ _).trans ?_
  exact pullback.lift_snd _ _ _

/-- Proposition 2.6 d): the forward functor
`Cht_{N,I,0}(S) → (X ∖ N)^I(S) × Bun_{𝒢,N}(S)^{Frob}` is essentially surjective. Whatever legs are
prescribed, a Frobenius-fixed point of `Bun_{𝒢,N}(S)` is, up to isomorphism, the image of an
`ω = 0` chtouca with these legs.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Bun.WithLevel.FrobeniusFixed.nonempty_iso_toFrobeniusFixed
    (Q : Bun.WithLevel.FrobeniusFixed p 𝒢 N S frob)
    (y : LegsOffLevel p N S I) :
    Nonempty ((Q.toChtouca (part := part) y).toFrobeniusFixed.Iso Q) := by
  have tot_eq : ∀ i, Bun.Hom.tot ((Q.toChtouca (part := part) y).chainHom i) = 𝟙 Q.G.tot := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ n hn =>
      change Bun.Hom.tot ((Q.toChtouca (part := part) y).chainHom n.castSucc) ≫ 𝟙 _ = _
      exact (Category.comp_id _).trans hn
  refine ⟨{
    hom := 𝟙 _
    base_eq := rfl
    hom_triv := Category.comp_id _
    hom_σ := ?_ }⟩
  change (Bun.Hom.tot ((Q.toChtouca (part := part) y).chainHom (Fin.last k)) ≫
    Q.σ.tot) ≫ 𝟙 _ = 𝟙 _ ≫ Q.σ.tot
  simp only [tot_eq, Category.comp_id]
  exact Category.id_comp _

/-- Proposition 2.6 d): the forward functor is faithful, since the component `G₀ ≅ G'₀` of an
isomorphism of `ω = 0` chtoucas determines all the others.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.BoundZero.Iso.hom_eq_of_hom_zero_eq
    {d e : Chtouca.BoundZero p 𝒢 N part S frob} (a b : d.Iso e)
    (h0 : a.hom 0 = b.hom 0) : a.hom = b.hom := by
  -- conjugating with the modifications expresses each component through the previous one
  have succ_tot (s : d.Iso e) (i : Fin k) : Bun.Hom.tot (s.hom i.succ) =
      (d.ext i).symm.hom ≫ Bun.Hom.tot (s.hom i.castSucc) ≫ (e.ext i).hom := by
    have lies : Bun.Hom.tot (s.hom i.castSucc) ≫ (e.G i.castSucc).proj =
        (d.G i.castSucc).proj := by
      rw [(Bun.Hom.isPullback (s.hom i.castSucc)).w, s.base_eq,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have comm := s.hom_ext i (d.G i.castSucc).proj
      (Scheme.Torsor.IsoOff.range_subset_compl_empty _)
      ⟨𝟙 _, Category.id_comp _⟩ ⟨_, lies⟩ (Category.id_comp _).symm
    rw [(e.ext i).app_eq_comp_hom] at comm
    change Bun.Hom.tot (s.hom i.castSucc) ≫ (e.ext i).hom =
      (d.ext i).hom ≫ Bun.Hom.tot (s.hom i.succ) at comm
    rw [comm, ← Category.assoc, (d.ext i).symm_hom_hom, Category.id_comp]
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ n hn =>
    refine Bun.Hom.ext ((a.base_eq _).trans (b.base_eq _).symm) ?_
    rw [succ_tot a, succ_tot b, hn]

/-- Since the legs stay away from `N`, the image of `N ×_{𝔽_q} S` is disjoint from the locus of
`φ_j`. -/
theorem HeckeChain.range_snd_subset (H : HeckeChain p 𝒢 N part S) (m : Fin k) :
    Set.range (snd (Over.mk N.subschemeι)
      ((Over.pullback p).obj S)).left ⊆ (legGraphLocus part H.leg m)ᶜ := by
  rintro _ ⟨w, rfl⟩ hw
  obtain ⟨l, -, s, hs⟩ := Set.mem_iUnion₂.mp hw
  apply H.leg_mem l s
  -- the point `w` has one image in `X`, whichever projection is used
  have viaSnd := congrArg (fun f => f w) (Over.w (snd (Over.mk N.subschemeι)
    ((Over.pullback p).obj S)))
  have viaFst := congrArg (fun f => f w) (Over.w (fst (Over.mk N.subschemeι)
    ((Over.pullback p).obj S)))
  simp only [Scheme.Hom.comp_apply, Over.pullback_obj_hom, Over.mk_hom] at viaSnd viaFst
  rw [Scheme.Hom.comp_apply, hs, viaSnd, ← viaFst, ← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, rfl⟩

namespace Chtouca.BoundZero

/-- Composing `ψ_{j-1}` with the extension of `φ_j` yields `ψ_j`. -/
theorem triv_ext_hom (d : Chtouca.BoundZero p 𝒢 N part S frob) (i : Fin k) :
    d.triv i.castSucc ≫ (d.ext i).hom = d.triv i.succ := by
  have onPoint := (d.ext i).app_eq_comp_hom _
    (Scheme.Torsor.IsoOff.range_subset_compl_empty _)
    ⟨d.triv i.castSucc, d.triv_proj i.castSucc⟩
  refine onPoint.symm.trans ?_
  refine (congrArg Subtype.val (d.ext_app i _ (d.range_snd_subset i) _ _)).trans ?_
  exact d.φ_triv i _

/-- Where `φ_j` is defined, it is postcomposition with the morphism of its extension. -/
theorem φ_app_eq_comp_hom (d : Chtouca.BoundZero p 𝒢 N part S frob) (i : Fin k)
    {T : Over X} (b : T ⟶ (Over.pullback p).obj S) (hb)
    (u : {u : T ⟶ (d.G i.castSucc).tot // u ≫ (d.G i.castSucc).proj = b}) :
    ((d.φ i).app b hb u).1 = u.1 ≫ (d.ext i).hom := by
  refine Eq.trans ?_ ((d.ext i).app_eq_comp_hom b
    (Scheme.Torsor.IsoOff.range_subset_compl_empty b) u)
  exact (congrArg Subtype.val
    (d.ext_app i b hb (Scheme.Torsor.IsoOff.range_subset_compl_empty b) u)).symm

/-- The map `G_j ≅ G₀` obtained by running backwards through the extended modifications. -/
def chainInv (d : Chtouca.BoundZero p 𝒢 N part S frob) :
    ∀ i : Fin (k + 1), (⟨S, d.G i⟩ : Bun p 𝒢) ⟶ ⟨S, d.G 0⟩ :=
  Fin.induction (motive := fun m => (⟨S, d.G m⟩ : Bun p 𝒢) ⟶ ⟨S, d.G 0⟩)
    (𝟙 _) (fun m r => (d.ext m).symm.toBunHom ≫ r)

theorem chainHom_base (d : Chtouca.BoundZero p 𝒢 N part S frob) (i : Fin (k + 1)) :
    Bun.Hom.base (d.chainHom i) = 𝟙 S := by
  induction i using Fin.induction with
  | zero => rfl
  | succ n hn =>
    change Bun.Hom.base (d.chainHom n.castSucc) ≫ 𝟙 S = 𝟙 S
    refine (Category.comp_id _).trans ?_
    exact hn

theorem chainInv_base (d : Chtouca.BoundZero p 𝒢 N part S frob) (i : Fin (k + 1)) :
    Bun.Hom.base (d.chainInv i) = 𝟙 S := by
  induction i using Fin.induction with
  | zero => rfl
  | succ n hn =>
    change 𝟙 S ≫ Bun.Hom.base (d.chainInv n.castSucc) = 𝟙 S
    refine (Category.id_comp _).trans ?_
    exact hn

variable
  (c : Chtouca.BoundZero p 𝒢 N part S frob)

theorem triv_chainHom (d : Chtouca.BoundZero p 𝒢 N part S frob) (m : Fin (k + 1)) :
    d.triv 0 ≫ Bun.Hom.tot (d.chainHom m) = d.triv m := by
  induction m using Fin.induction with
  | zero => exact Category.comp_id _
  | succ n hn =>
    change d.triv 0 ≫ Bun.Hom.tot (d.chainHom n.castSucc) ≫ (d.ext n).hom = d.triv n.succ
    rw [← Category.assoc, hn]
    exact d.triv_ext_hom n

theorem triv_chainInv (d : Chtouca.BoundZero p 𝒢 N part S frob) (m : Fin (k + 1)) :
    d.triv m ≫ Bun.Hom.tot (d.chainInv m) = d.triv 0 := by
  induction m using Fin.induction with
  | zero => exact Category.comp_id _
  | succ n hn =>
    have back : d.triv n.succ ≫ (d.ext n).symm.hom = d.triv n.castSucc := by
      rw [← d.triv_ext_hom n, Category.assoc, (d.ext n).hom_symm_hom, Category.comp_id]
    change d.triv n.succ ≫ (d.ext n).symm.hom ≫ Bun.Hom.tot (d.chainInv n.castSucc) =
      d.triv 0
    rw [← Category.assoc, back, hn]

theorem chainInv_chainHom (d : Chtouca.BoundZero p 𝒢 N part S frob) (m : Fin (k + 1)) :
    Bun.Hom.tot (d.chainInv m) ≫ Bun.Hom.tot (d.chainHom m) = 𝟙 _ := by
  induction m using Fin.induction with
  | zero => exact Category.id_comp _
  | succ n hn =>
    -- cancel the inner chains, which leaves one modification next to its inverse
    change ((d.ext n).symm.hom ≫ Bun.Hom.tot (d.chainInv n.castSucc)) ≫
      Bun.Hom.tot (d.chainHom n.castSucc) ≫ (d.ext n).hom = _
    rw [Category.assoc, ← Category.assoc (Bun.Hom.tot (d.chainInv n.castSucc)), hn,
      Category.id_comp]
    exact (d.ext n).symm_hom_hom

end Chtouca.BoundZero

/-- Proposition 2.6 d), the forward functor is full: given two `ω = 0` chtoucas with equal legs,
any isomorphism between their Frobenius-fixed points comes from an isomorphism of the chtoucas,
namely `G_j ≅ G₀ ≅ G'₀ ≅ G'_j` along the extended modifications.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.BoundZero.Iso.exists_of_toFrobeniusFixed {d e :
      Chtouca.BoundZero p 𝒢 N part S frob}
    (hlegs : d.legs = e.legs) (a : d.toFrobeniusFixed.Iso e.toFrobeniusFixed) :
    ∃ b : d.Iso e, b.hom 0 = a.hom := by
  have same : d.leg = e.leg := by
    funext l
    refine pullback.hom_ext ((d.leg_fst l).trans (e.leg_fst l).symm) ?_
    have hl := congrArg (fun y : LegsOffLevel p N S I => y.1 l ≫ Scheme.Opens.ι _) hlegs
    simp only [HeckeChain.legs, HeckeChain.charMorphism, IsOpenImmersion.lift_fac] at hl
    exact hl
  -- conjugating `a` along the chains gives maps above `𝟙 S`
  have over : ∀ m, Bun.Hom.base (d.chainInv m ≫ a.hom ≫ e.chainHom m) = 𝟙 S := fun m => by
    change Bun.Hom.base (d.chainInv m) ≫
      Bun.Hom.base a.hom ≫ Bun.Hom.base (e.chainHom m) = _
    rw [e.chainHom_base, a.base_eq, d.chainInv_base, Category.comp_id, Category.comp_id]
  -- these maps carry one level structure to the other
  have level : ∀ m,
      d.triv m ≫ Bun.Hom.tot (d.chainInv m ≫ a.hom ≫ e.chainHom m) = e.triv m := fun m => by
    change d.triv m ≫ Bun.Hom.tot (d.chainInv m) ≫
      Bun.Hom.tot a.hom ≫ Bun.Hom.tot (e.chainHom m) = _
    rw [← Category.assoc, d.triv_chainInv, ← Category.assoc]
    exact (eq_whisker a.hom_triv (Bun.Hom.tot (e.chainHom m))).trans (e.triv_chainHom m)
  -- and they form commutative squares with the extended modifications
  have square : ∀ (m : Fin k) {T : Over X} (b : T ⟶ (Over.pullback p).obj S) hb hb'
      (u : {u : T ⟶ (d.G m.castSucc).tot // u ≫ (d.G m.castSucc).proj = b})
      (v : {v : T ⟶ (e.G m.castSucc).tot // v ≫ (e.G m.castSucc).proj = b}),
      v.1 = u.1 ≫ Bun.Hom.tot (d.chainInv m.castSucc ≫ a.hom ≫ e.chainHom m.castSucc) →
        ((e.ext m).app b hb' v).1 = ((d.ext m).app b hb u).1 ≫
          Bun.Hom.tot (d.chainInv m.succ ≫ a.hom ≫ e.chainHom m.succ) := by
    intro m T b hb hb' u v huv
    have round := (d.ext m).hom_symm_hom
    rw [(e.ext m).app_eq_comp_hom, (d.ext m).app_eq_comp_hom, huv]
    change (u.1 ≫ Bun.Hom.tot (d.chainInv m.castSucc) ≫ Bun.Hom.tot a.hom ≫
        Bun.Hom.tot (e.chainHom m.castSucc)) ≫ (e.ext m).hom =
      (u.1 ≫ (d.ext m).hom) ≫
        ((d.ext m).symm.hom ≫ Bun.Hom.tot (d.chainInv m.castSucc)) ≫
          Bun.Hom.tot a.hom ≫ Bun.Hom.tot (e.chainHom m.castSucc) ≫ (e.ext m).hom
    simp only [Category.assoc]
    rw [← Category.assoc (d.ext m).hom, round, Category.id_comp]
  -- going from `G_k` to `G₀` and back before applying `σ` changes nothing
  have loop : Bun.Hom.tot (d.chainInv (Fin.last k)) ≫
      Bun.Hom.tot (d.chainHom (Fin.last k)) ≫ d.σ.tot = d.σ.tot := by
    rw [← Category.assoc, d.chainInv_chainHom, Category.id_comp]
  refine ⟨{
    leg_eq := same
    hom := fun m => d.chainInv m ≫ a.hom ≫ e.chainHom m
    base_eq := fun m => over m
    hom_triv := fun m => level m
    hom_φ := fun m T b hb hb' u v huv => by
      rw [← d.ext_app m b hb (Scheme.Torsor.IsoOff.range_subset_compl_empty _),
        ← e.ext_app m b hb' (Scheme.Torsor.IsoOff.range_subset_compl_empty _)]
      exact square m b _ _ u v huv
    hom_σ := by
      change d.σ.tot ≫ 𝟙 _ ≫ Bun.Hom.tot a.hom ≫ 𝟙 _ =
        (Bun.Hom.tot (d.chainInv (Fin.last k)) ≫
          Bun.Hom.tot a.hom ≫ Bun.Hom.tot (e.chainHom (Fin.last k))) ≫ e.σ.tot
      rw [Category.id_comp, Category.comp_id, ← loop]
      simp only [Category.assoc]
      refine whisker_eq _ ?_
      exact (Category.assoc _ _ _).symm.trans a.hom_σ
    hom_ext := fun m T b hb u v huv => square m b hb hb u v huv }, ?_⟩
  change d.chainInv 0 ≫ a.hom ≫ e.chainHom 0 = a.hom
  refine (Category.id_comp _).trans ?_
  exact Category.comp_id _

/-- Proposition 2.6 d), the unit: an `ω = 0` chtouca can be recovered, up to isomorphism, from its
legs together with its Frobenius-fixed point of `Bun_{𝒢,N}(S)`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem Chtouca.BoundZero.nonempty_iso_toChtouca
    (d : Chtouca.BoundZero p 𝒢 N part S frob) :
    Nonempty (d.Iso (d.toFrobeniusFixed.toChtouca d.legs)) := by
  let q := d.toFrobeniusFixed.toChtouca (part := part) d.legs
  have tot_eq : ∀ m, Bun.Hom.tot (q.chainHom m) = 𝟙 (d.G 0).tot := by
    intro m
    induction m using Fin.induction with
    | zero => rfl
    | succ n hn =>
      change Bun.Hom.tot (q.chainHom n.castSucc) ≫ 𝟙 _ = _
      exact (Category.comp_id _).trans hn
  have fixed : d.toFrobeniusFixed.Iso q.toFrobeniusFixed := {
    hom := 𝟙 _
    base_eq := rfl
    hom_triv := Category.comp_id _
    hom_σ := by
      change (Bun.Hom.tot (d.chainHom (Fin.last k)) ≫ d.σ.tot) ≫ 𝟙 _ =
        𝟙 _ ≫ Bun.Hom.tot (q.chainHom (Fin.last k)) ≫
          Bun.Hom.tot (d.chainHom (Fin.last k)) ≫ d.σ.tot
      rw [tot_eq, Category.comp_id, Category.id_comp]
      exact (Category.id_comp _).symm }
  have lifted :=
    Chtouca.BoundZero.Iso.exists_of_toFrobeniusFixed
      (Bun.WithLevel.FrobeniusFixed.legs_toChtouca _ _).symm fixed
  exact lifted.nonempty

/-- `γ` does not change legs: block `j` has as its legs the `x_i` with `i ∈ I_j`.
Catalogue: nt-con-the-morphism-from-a-chtouca-stack-to-a-product-of-single-leg. -/
theorem Chtouca.toBlocks_charMorphism (d : Chtouca p 𝒢 N part S frob) (m : Fin k)
    (l : part ⁻¹' {m}) :
    (d.toBlocks m).charMorphism l = d.charMorphism l.1 :=
  rfl

/-- `γ` does not change torsors: block `j` consists of `G_{j-1} ⇢ G_j` with the level structures
`ψ_{j-1}` and `ψ_j`.
Catalogue: nt-con-the-morphism-from-a-chtouca-stack-to-a-product-of-single-leg. -/
theorem Chtouca.toBlocks_G (d : Chtouca p 𝒢 N part S frob) (m : Fin k) :
    (d.toBlocks m).G 0 = d.G m.castSucc ∧
      (d.toBlocks m).G 1 = d.G m.succ ∧
      HEq ((d.toBlocks m).triv 0) (d.triv m.castSucc) ∧
      HEq ((d.toBlocks m).triv 1) (d.triv m.succ) :=
  ⟨rfl, rfl, HEq.refl _, HEq.refl _⟩

/-- `π` is compatible with the characteristic morphisms: `p_{N,I} ∘ π = p_{N,I}`.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
theorem Chtouca.coarsen_charMorphism {n : ℕ} (d : Chtouca p 𝒢 N part S frob)
    (r : Fin k → Fin n) (hr : Monotone r) :
    (d.coarsen r hr).charMorphism = d.charMorphism :=
  rfl

/-- Coarsening along the identity changes neither the legs nor the torsors.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
theorem Chtouca.coarsen_id (d : Chtouca p 𝒢 N part S frob) :
    (d.coarsen id monotone_id).leg = d.leg ∧
      (d.coarsen id monotone_id).G = d.G := by
  constructor
  · rfl
  · funext m
    refine congrArg d.G (Fin.ext ?_)
    change coarseStart id (m : ℕ) = (m : ℕ)
    simp only [Fin.card_filter_val_lt, coarseStart, id]
    omega

/-- The source and target of `σ`, that is `G_k` and `G₀`, are unchanged by `π`.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
theorem Chtouca.coarsen_G_zero_last {n : ℕ} (d : Chtouca p 𝒢 N part S frob)
    (r : Fin k → Fin n) (hr : Monotone r) :
    (d.coarsen r hr).G 0 = d.G 0 ∧
      (d.coarsen r hr).G (Fin.last n) = d.G (Fin.last k) := by
  refine ⟨congrArg d.G (Fin.ext ?_), congrArg d.G (Fin.ext ?_)⟩
  · simp only [coarseStart, Fin.val_zero, Nat.not_lt_zero, Finset.filter_false,
      Finset.card_empty]
  · change coarseStart r n = k
    rw [coarseStart, Finset.filter_true_of_mem fun l _ => (r l).2, Finset.card_univ,
      Fintype.card_fin]

/-- The unit of `G(𝒪_N)` fixes every chtouca.
Catalogue: nt-con-g-o-n-action-on-the-chtouca-stack. -/
theorem Chtouca.one_smul (d : Chtouca p 𝒢 N part S frob) :
    (1 : Over.mk N.subschemeι ⟶ 𝒢) • d = d :=
  Chtouca.mk_triv_congr d
    (funext fun m => by rw [MonObj.comp_one, _root_.one_smul]) _ _ _ _ _ _

/-- `G(𝒪_N)` acts from the left: acting by `g h` is acting by `h` and then by `g`.
Catalogue: nt-con-g-o-n-action-on-the-chtouca-stack. -/
theorem Chtouca.mul_smul (a b : Over.mk N.subschemeι ⟶ 𝒢)
    (d : Chtouca p 𝒢 N part S frob) :
    (a * b) • d = a • b • d :=
  Chtouca.mk_triv_congr d
    (funext fun m => by
      rw [MonObj.comp_mul, SemigroupAction.mul_smul]
      rfl) _ _ _ _ _ _

/-- An element `g` stabilising a chtouca also stabilises the level structure `ψ₀`.
Catalogue: nt-con-g-o-n-action-on-the-chtouca-stack. -/
theorem Chtouca.smul_triv_zero_of_smul_eq
    {a : Over.mk N.subschemeι ⟶ 𝒢} {d : Chtouca p 𝒢 N part S frob} (fix : a • d = d) :
    (fst (Over.mk N.subschemeι) ((Over.pullback p).obj S) ≫ a) • d.triv 0 =
      d.triv 0 := by
  have same : HEq ((a • d).triv 0) (d.triv 0) := by rw [fix]
  exact eq_of_heq same

/-- `Cht^{≤µ}` is stable under the action of `G(𝒪_N)`.
Catalogue: nt-con-g-o-n-action-on-the-chtouca-stack. -/
theorem Chtouca.smul_mem_truncation_iff
    (U : Set (Bun p 𝒢)) (a : Over.mk N.subschemeι ⟶ 𝒢) (d : Chtouca p 𝒢 N part S frob) :
    a • d ∈ Chtouca.truncation U ↔ d ∈ Chtouca.truncation U :=
  Iff.rfl

section NonSplit

variable [IrreducibleSpace X]
variable {H : Over (Spec (X.residueField (genericPoint X)))} [GrpObj H]
variable {Para : ∀ (x : X) (K : Over (Spec (X.presheaf.stalk x))) [GrpObj K], Prop}
variable {R : ParahoricModel X H Para}

/-- Every leg of a non-split chtouca has its image in `U ∖ N = X ∖ N̂`.
Catalogue: nt-def-moduli-stack-of-g-shtukas-2. -/
theorem ParahoricModel.Chtouca.range_leg_subset
    (d : R.Chtouca p N part S frob) (l : I) :
    Set.range (d.1.leg l ≫ pullback.snd S.hom p) ⊆
      (R.reductiveLocus : Set X) ∩ (N.support.compl : Set X) := by
  intro y hy
  have good := d.2 l hy
  obtain ⟨s, rfl⟩ := hy
  exact ⟨good, d.1.leg_mem l s⟩

/-- When `U = X`, i.e. `G` is reductive everywhere on `X`, the non-split condition is empty and
all chtoucas satisfy it.
Catalogue: nt-def-moduli-stack-of-g-shtukas-2. -/
theorem ParahoricModel.Chtouca.val_surjective_of_top
    (hR : R.reductiveLocus = ⊤) :
    Function.Surjective (Subtype.val : R.Chtouca p N part S frob → _) := by
  intro d
  refine ⟨⟨d, fun l => ?_⟩, rfl⟩
  simp only [hR, TopologicalSpace.Opens.coe_top, Set.subset_univ]

end NonSplit

/-- For `I₁ = I` the partial Frobenius `Frob_I` is the total one, `x ↦ x ∘ Frob_S`.
Catalogue: nt-con-partial-frobenius-morphism. -/
theorem partialFrobeniusLegs_univ (y : I → (S.left ⟶ X)) :
    partialFrobeniusLegs frob Set.univ y = fun l => frob.left ≫ y l := by
  funext l
  simp only [partialFrobeniusLegs, Set.mem_univ, ↓reduceIte]

/-- For `I₁ = ∅` the partial Frobenius `Frob_∅` does nothing.
Catalogue: nt-con-partial-frobenius-morphism. -/
theorem partialFrobeniusLegs_empty (y : I → (S.left ⟶ X)) :
    partialFrobeniusLegs frob ∅ y = y := by
  funext l
  simp only [partialFrobeniusLegs, Set.mem_empty_iff_false, ↓reduceIte]

/-- Applying `Frob_{I₁}` and then `Frob_{I ∖ I₁}` gives the total Frobenius.
Catalogue: nt-con-partial-frobenius-morphism. -/
theorem partialFrobeniusLegs_compl (J : Set I) [DecidablePred (· ∈ J)]
    (y : I → (S.left ⟶ X)) :
    partialFrobeniusLegs frob Jᶜ (partialFrobeniusLegs frob J y) =
      fun l => frob.left ≫ y l := by
  funext l
  by_cases hl : l ∈ J <;>
    simp only [partialFrobeniusLegs, Set.mem_compl_iff, hl, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

end AlgebraicGeometry

namespace AlgebraicGeometry.ChtoucaF4Model

section Trivial

variable {𝒞 : Type*} [Category 𝒞]
variable [CartesianMonoidalCategory 𝒞]
variable (G Y : 𝒞) [GrpObj G]

/-- The action of `G` on `G ⊗ Y` that multiplies the `G`-factor on the left and leaves `Y` alone. -/
abbrev trivialModObj : ModObj G (G ⊗ Y) :=
  { smul := (α_ G G Y).inv ≫ μ ▷ Y
    one_smul := by
      apply CartesianMonoidalCategory.hom_ext
      all_goals
        simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
          selfLeftAction_actionUnitIso, leftUnitor_hom, Category.assoc,
          Iso.hom_inv_id_assoc, whiskerRight_tensor, whiskerRight_fst,
          whiskerRight_fst_assoc, whiskerRight_snd, associator_inv_fst_snd,
          associator_inv_snd, MonObj.one_eq_one, MonObj.mul_eq_mul,
          MonObj.comp_mul, MonObj.comp_one, one_mul]
    mul_smul := by
      apply CartesianMonoidalCategory.hom_ext
      all_goals
        simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
          selfLeftAction_actionHomRight, selfLeftAction_actionAssocIso,
          Category.assoc, Iso.hom_inv_id_assoc, whiskerRight_tensor,
          whiskerRight_fst, whiskerRight_fst_assoc, whiskerRight_snd,
          whiskerLeft_comp, whiskerLeft_fst, whiskerLeft_snd_assoc,
          associator_inv_fst_fst, associator_inv_fst_fst_assoc,
          associator_inv_fst_snd, associator_inv_snd, associator_hom_fst,
          associator_hom_snd_fst, associator_hom_snd_snd_assoc,
          MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc] }

attribute [local instance]
  trivialModObj in
theorem trivial_smul :
    ModObj.smul (M := G) (X := G ⊗ Y) = (α_ G G Y).inv ≫ μ ▷ Y :=
  rfl

attribute [local instance]
  trivialModObj in
theorem trivial_smul_snd :
    ModObj.smul (M := G) (X := G ⊗ Y) ≫ snd G Y =
      snd G (G ⊗ Y) ≫ snd G Y := by
  simp only [trivial_smul, selfLeftAction_actionObj, Category.assoc,
    whiskerRight_snd, associator_inv_snd]

attribute [local instance]
  trivialModObj in
theorem isIso_trivial_shear
    [HasPullbacks 𝒞] : IsIso
      (pullback.lift (ModObj.smul (M := G) (X := G ⊗ Y))
        (snd G (G ⊗ Y)) (trivial_smul_snd G Y)) := by
  -- on a pair `(p, q)` in one fibre, the inverse has the value `(p q⁻¹, q)`
  refine ⟨lift
      ((pullback.fst (snd G Y) (snd G Y) ≫ fst G Y) *
        (pullback.snd (snd G Y) (snd G Y) ≫ fst G Y)⁻¹)
      (pullback.snd _ _), ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext (X := G) (Y := G ⊗ Y) _ _ ?_ ?_
    · simp only [Category.assoc, Category.id_comp, GrpObj.comp_inv, MonObj.comp_mul,
        lift_fst, lift_snd, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
      simp only [trivial_smul, selfLeftAction_actionObj, Category.assoc,
        MonObj.mul_eq_mul, MonObj.comp_mul, whiskerRight_fst,
        associator_inv_fst_fst, associator_inv_fst_snd, mul_inv_cancel_right]
    · simp only [Category.assoc, Category.id_comp, GrpObj.comp_inv, MonObj.comp_mul,
        lift_fst, lift_snd, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
  · apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, lift_snd, pullback.lift_fst,
        pullback.lift_snd]
      refine CartesianMonoidalCategory.hom_ext (X := G) (Y := Y) _ _ ?_ ?_
      · simp only [trivial_smul, selfLeftAction_actionObj, Category.assoc,
          MonObj.mul_eq_mul, MonObj.comp_mul, whiskerRight_fst, lift_fst,
          lift_snd_assoc, associator_inv_fst_fst, associator_inv_fst_snd,
          inv_mul_cancel_right]
      · simp only [trivial_smul, selfLeftAction_actionObj, Category.assoc,
          whiskerRight_snd, lift_snd_assoc, associator_inv_snd,
          pullback.condition]
    · simp only [Category.assoc, Category.id_comp, lift_snd, pullback.lift_fst,
        pullback.lift_snd]

variable {B : Scheme.{0}}
variable (H E : Over B)
variable [GrpObj H]

theorem surjective_snd :
    Surjective (snd H E).left := by
  rw [Over.snd_left]
  -- the projection has a section, given by the unit of the group
  obtain ⟨e, he⟩ :
      ∃ e : E.left ⟶ pullback H.hom E.hom,
        e ≫ pullback.snd H.hom E.hom = 𝟙 E.left := by
    refine ⟨pullback.lift (E.hom ≫ (η[H]).left) (𝟙 E.left) ?_,
      pullback.lift_snd _ _ _⟩
    simp only [Category.assoc, Category.id_comp, Category.comp_id, Over.w,
      Over.tensorUnit_hom]
  have onto : Surjective (e ≫ pullback.snd H.hom E.hom) := by
    rw [he]
    infer_instance
  exact Surjective.of_comp e _

/-- The trivial torsor under a group `H` over `B`: the product `H ×_B E` with its projection
to `E`. -/
def trivialTorsor
    [Flat H.hom] [LocallyOfFinitePresentation H.hom] :
    Scheme.Torsor H E :=
  let := trivialModObj H E
  { tot := H ⊗ E
    proj := snd H E
    smul_proj := trivial_smul_snd H E
    isIso_act := isIso_trivial_shear H E
    flat := by
      rw [Over.snd_left]
      infer_instance
    surjective := surjective_snd H E
    locallyOfFinitePresentation := by
      rw [Over.snd_left]
      infer_instance }

end Trivial

/-- The polynomial ring `𝔽_2[t]`. -/
abbrev R : Type :=
  Polynomial (ZMod 2)

/-- The field `𝔽_4` with four elements. -/
abbrev F4 : Type :=
  GaloisField 2 2

/-- We take `S₀ = Spec ℤ` as base. It is terminal, and for `𝔽_2`-schemes the products
`X ×_{Spec ℤ} S` and `X ×_{𝔽_2} S` agree. -/
abbrev S₀ : Scheme.{0} :=
  Spec (.of ℤ)

/-- The affine line `X = Spec 𝔽_2[t] = 𝔸¹_{𝔽_2}`, which serves as the curve. -/
abbrev A1 : Scheme.{0} :=
  Spec (.of R)

/-- The unique morphism from `X` to `Spec ℤ`. -/
def pA : A1 ⟶ S₀ :=
  specZIsTerminal.from _

/-- The multiplicative group `𝔾_m = Spec 𝔽_2[t][T, T⁻¹]`, a split torus over `X`. -/
abbrev Gm : Over A1 :=
  (Spec (.of (LaurentPolynomial R))).asOver A1

instance : Flat Gm.hom :=
  HasRingHomProperty.Spec_iff.2 <|
    RingHom.flat_algebraMap_iff.2 inferInstance

instance :
    Algebra.FinitePresentation R (LaurentPolynomial R) := by
  -- `R → R[T] → R[T, T⁻¹]`, where the second map inverts `T`
  have tower : IsScalarTower R (Polynomial R) (LaurentPolynomial R) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    rw [LaurentPolynomial.algebraMap_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.algebraMap_apply,
      Polynomial.toLaurent_C]
  have loc : IsLocalization.Away (Polynomial.X : Polynomial R) (LaurentPolynomial R) := by
    refine LaurentPolynomial.isLocalization (R := R)
  have fp : Algebra.FinitePresentation (Polynomial R) (LaurentPolynomial R) :=
    IsLocalization.Away.finitePresentation (Polynomial.X (R := R))
  exact Algebra.FinitePresentation.trans R
    (Polynomial R) (LaurentPolynomial R)

instance :
    LocallyOfFinitePresentation Gm.hom :=
  HasRingHomProperty.Spec_iff.2 <|
    RingHom.finitePresentation_algebraMap.2 inferInstance

/-- `S = Spec 𝔽_4`, over which the example chtouca lives. -/
abbrev S : Over S₀ :=
  Over.mk (specZIsTerminal.from (Spec (.of F4)))

/-- The Frobenius endomorphism of `S = Spec 𝔽_4`, induced by squaring on `𝔽_4`. -/
def frobS : S ⟶ S :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (frobenius F4 2)))
    (specZIsTerminal.hom_ext _ _)

/-- Frobenius on `S` is a nontrivial endomorphism, as squaring fixes only `𝔽_2` inside `𝔽_4`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
theorem frobS_ne_id :
    frobS ≠ 𝟙 S := by
  intro same
  have onSpec : Spec.map (CommRingCat.ofHom (frobenius F4 2)) = Spec.map (𝟙 _) := by
    rw [Spec.map_id]
    exact congrArg CommaMorphism.left same
  have onRings := congrArg CommRingCat.Hom.hom (Spec.map_injective onSpec)
  have idem (c : F4) : c ^ 2 = c := by
    have hc := congrArg (fun g : F4 →+* F4 => g c) onRings
    simpa only [frobenius_def, RingHom.id_apply, CommRingCat.hom_id,
      CommRingCat.hom_ofHom] using hc
  -- an idempotent of a field is `0` or `1`, which leaves too few elements
  have zeroOne (c : F4) : c = 0 ∨ c = 1 := by
    rcases eq_or_ne c 0 with zero | nonzero
    · exact Or.inl zero
    · refine Or.inr (mul_left_cancel₀ nonzero ?_)
      rw [mul_one, ← sq, idem]
  classical
  letI := Fintype.ofFinite F4
  have four : Fintype.card F4 = 4 :=
    calc
      Fintype.card F4 = Nat.card F4 := Nat.card_eq_fintype_card.symm
      _ = 2 ^ 2 := GaloisField.card 2 2 (by norm_num)
      _ = 4 := by norm_num
  have every : (Finset.univ : Finset F4) ⊆ {0, 1} := by
    intro c _
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact zeroOne c
  have few := (Finset.card_le_card every).trans Finset.card_le_two
  rw [Finset.card_univ, four] at few
  exact absurd few (by norm_num)

/-- The base change `Y = X ×_{S₀} S`, that is `𝔸¹_{𝔽_4}`. -/
abbrev Y : Over A1 :=
  (Over.pullback pA).obj S

/-- The rational point of `X` given by evaluating `t` at `1 ∈ 𝔽_2`. -/
def x₀ : Spec (.of (ZMod 2)) ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1))

/-- The morphism `Spec 𝔽_4 → Spec 𝔽_2` of the field extension. -/
def a₄ : Spec (.of F4) ⟶ Spec (.of (ZMod 2)) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

/-- The leg `x₁` is the constant point `t = 1`; this is its graph `Γ_{x₁} : S → X ×_{S₀} S`. -/
def leg₁ : S.left ⟶ Y.left :=
  pullback.lift
    (𝟙 _) (a₄ ≫ x₀)
    (specZIsTerminal.hom_ext _ _)

instance (T : Scheme.{0}) :
    Subsingleton (T ⟶ Spec (.of (ZMod 2))) := by
  -- by adjunction, such morphisms are ring maps out of `ℤ/2`
  constructor
  intro f g
  refine Equiv.injective
    (ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of (ZMod 2)))).symm ?_
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

/-- If `t - 1` vanishes at a point of `Y`, then that point is on the graph of the leg. -/
theorem mem_range_leg₁ (v : Y.left)
    (hv : Polynomial.X - 1 ∈ (Y.hom v).asIdeal) :
    v ∈ Set.range leg₁ := by
  -- the image of `x₀` is the closed set `t = 1`
  have image : Set.range x₀ =
      PrimeSpectrum.zeroLocus (RingHom.ker
        (Polynomial.evalRingHom (1 : ZMod 2)) : Set R) :=
    range_comap_of_surjective
      _ (Polynomial.evalRingHom (1 : ZMod 2))
      (fun r => ⟨Polynomial.C r, Polynomial.eval_C⟩)
  have onLocus : ∀ P : PrimeSpectrum R, Polynomial.X - 1 ∈ P.asIdeal →
      P ∈ PrimeSpectrum.zeroLocus (RingHom.ker
        (Polynomial.evalRingHom (1 : ZMod 2)) : Set R) := by
    intro P hP
    rw [PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe,
      Polynomial.ker_evalRingHom, Ideal.span_singleton_le_iff_mem,
      map_one]
    exact hP
  have below : Y.hom v ∈ Set.range x₀ := (Set.ext_iff.mp image _).mpr (onLocus _ hv)
  -- hence `v` lifts to the fibre product of `Y` with the point `x₀`
  have inFibre : v ∈ Set.range (pullback.fst Y.hom x₀) := by
    rw [Scheme.Pullback.range_fst]
    exact below
  obtain ⟨z, rfl⟩ := inFibre
  -- on that fibre product the inclusion into `Y` factors through the leg
  have factor : (pullback.fst Y.hom x₀ ≫ pullback.fst S.hom pA) ≫ leg₁ =
      pullback.fst Y.hom x₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, leg₁,
        pullback.lift_fst, Category.comp_id]
    · have square := pullback.condition (f := Y.hom) (g := x₀)
      rw [Category.assoc, leg₁,
        pullback.lift_snd]
      refine Eq.trans ?_ square.symm
      rw [← Category.assoc]
      congr 1
      exact Subsingleton.elim _ _
  refine ⟨(pullback.fst Y.hom x₀ ≫
    pullback.fst S.hom pA) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, factor]

/-- The ring `𝔽_2[t]` with `t - 1` inverted. -/
abbrev Rf : Type :=
  Localization.Away (Polynomial.X - 1 : R)

/-- The inclusion of the basic open `D(t - 1)` in `X`. -/
def jf : Spec (.of Rf) ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (algebraMap R Rf))

instance : IsOpenImmersion jf :=
  IsOpenImmersion.of_isLocalization (Polynomial.X - 1 : R)

/-- The unit `t - 1` on `D(t - 1)`, seen as a morphism to `𝔾_m`. -/
def uf :
    Spec (.of Rf) ⟶ Gm.left :=
  Spec.map <| CommRingCat.ofHom <|
    LaurentPolynomial.eval₂
      (algebraMap R Rf)
      (IsLocalization.Away.algebraMap_isUnit
        (Polynomial.X - 1 : R)).unit

theorem uf_hom :
    uf ≫ Gm.hom = jf := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun r => ?_
  simp only [RingHom.comp_apply, RingHom.id_apply, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, Algebra.algebraMap_self,
    LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]

/-- The partition of a single leg into a single block. -/
abbrev part₁ : Fin 1 → Fin 1 :=
  fun _ => 0

/-- No level structure: `N` is the empty subscheme, cut out by the unit ideal. -/
abbrev N₀ : A1.IdealSheafData := ⊤

theorem range_jf
    {T : Over A1} (b : T ⟶ Y)
    (hb : Set.range b.left ⊆
      (legGraphLocus part₁ (fun _ => leg₁) 0)ᶜ) :
    Set.range (b.left ≫ Y.hom) ⊆
      Set.range jf := by
  have image : Set.range jf =
      (PrimeSpectrum.basicOpen (Polynomial.X - 1 : R) :
        Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range
      Rf _
  rintro _ ⟨z, rfl⟩
  rw [image]
  intro hz
  refine hb ⟨z, rfl⟩ (Set.mem_iUnion₂.mpr ?_)
  exact ⟨0, rfl, mem_range_leg₁ _ hz⟩

/-- For a `T`-point of `Y` that avoids the leg, the function `t - 1` is invertible on `T`; this is
the resulting `X`-morphism `T ⟶ 𝔾_m`. -/
def unitAt
    {T : Over A1} (b : T ⟶ Y)
    (hb : Set.range b.left ⊆
      (legGraphLocus part₁ (fun _ => leg₁) 0)ᶜ) :
    T ⟶ Gm :=
  Over.homMk
    (IsOpenImmersion.lift jf (b.left ≫ Y.hom) (range_jf b hb) ≫ uf)
    (by
      rw [Category.assoc, uf_hom, IsOpenImmersion.lift_fac]
      exact Over.w b)

theorem comp_unitAt {T T' : Over A1}
    (r : T' ⟶ T) (b : T ⟶ Y) (hb hrb) :
    unitAt (r ≫ b) hrb =
      r ≫ unitAt b hb := by
  apply Over.OverMorphism.ext
  change
    IsOpenImmersion.lift jf ((r ≫ b).left ≫ Y.hom) _ ≫ uf =
      r.left ≫ IsOpenImmersion.lift jf (b.left ≫ Y.hom) _ ≫ uf
  rw [← Category.assoc,
    IsOpenImmersion.comp_lift]
  simp only [Category.assoc, Over.comp_left]

/-- `𝔾_m ×_X Y` as a trivial torsor over `Y`. -/
abbrev G₀ : Scheme.Torsor Gm Y :=
  trivialTorsor Gm Y

/-- The `𝔾_m`-coordinate on `𝔾_m ×_X Y`. -/
abbrev fstG : G₀.tot ⟶ Gm :=
  fst Gm Y

/-- The `T`-point of `𝔾_m ×_X Y` with the given two coordinates. -/
abbrev liftG {T : Over A1}
    (c : T ⟶ Gm) (b : T ⟶ Y) : T ⟶ G₀.tot :=
  lift c b

theorem liftG_fst {T : Over A1}
    (c : T ⟶ Gm) (b : T ⟶ Y) : liftG c b ≫ fstG = c :=
  lift_fst c b

theorem liftG_proj {T : Over A1}
    (c : T ⟶ Gm) (b : T ⟶ Y) : liftG c b ≫ G₀.proj = b :=
  lift_snd c b

theorem homG_ext {T : Over A1}
    {u v : T ⟶ G₀.tot}
    (hfst : u ≫ fstG = v ≫ fstG)
    (hproj : u ≫ G₀.proj = v ≫ G₀.proj) :
    u = v :=
  CartesianMonoidalCategory.hom_ext
    (X := Gm) (Y := Y) u v hfst hproj

theorem comp_liftG {T T' : Over A1}
    (r : T' ⟶ T) (c : T ⟶ Gm) (b : T ⟶ Y) :
    r ≫ liftG c b = liftG (r ≫ c) (r ≫ b) :=
  comp_lift r c b

theorem smul_fst_aux {T : Over A1}
    (c : T ⟶ Gm) (u : T ⟶ Gm ⊗ Y) :
    (lift c u ≫ (α_ Gm Gm Y).inv ≫ μ ▷ Y) ≫ fst Gm Y =
      lift c (u ≫ fst Gm Y) ≫ μ := by
  have pair : lift c u ≫ (α_ Gm Gm Y).inv ≫ fst (Gm ⊗ Gm) Y =
      lift c (u ≫ fst Gm Y) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    all_goals
      simp only [Category.assoc, lift_fst, lift_snd, lift_snd_assoc,
        associator_inv_fst_fst, associator_inv_fst_fst_assoc,
        associator_inv_fst_snd, associator_inv_fst_snd_assoc]
  rw [Category.assoc, Category.assoc, whiskerRight_fst, ← pair, Category.assoc, Category.assoc]

theorem smul_fst {T : Over A1}
    (c : T ⟶ Gm) (u : T ⟶ G₀.tot) :
    (c • u) ≫ fstG = c * (u ≫ fstG) :=
  smul_fst_aux c u

/-- Multiplication by `t - 1` on the trivial `𝔾_m`-torsor over `𝔸¹_{𝔽_4}`, away from the leg
`t = 1`. Since `t - 1` is not invertible in `𝔽_4[t]`, this modification has no extension across
the leg. -/
def isoOffTranslation :
    G₀.IsoOff G₀ (legGraphLocus part₁ (fun _ => leg₁) 0) where
  app b hb :=
    { toFun := fun u => ⟨liftG ((u.1 ≫ fstG) * unitAt b hb) b, liftG_proj _ _⟩
      invFun := fun u => ⟨liftG ((u.1 ≫ fstG) * (unitAt b hb)⁻¹) b, liftG_proj _ _⟩
      left_inv := fun u => Subtype.ext (homG_ext
        (by
          rw [liftG_fst, liftG_fst, mul_assoc,
            mul_inv_cancel, mul_one])
        (by
          rw [liftG_proj]
          exact u.2.symm))
      right_inv := fun u => Subtype.ext (homG_ext
        (by
          rw [liftG_fst, liftG_fst, mul_assoc,
            inv_mul_cancel, mul_one])
        (by
          rw [liftG_proj]
          exact u.2.symm)) }
  natural r b hb hrb u v huv := by
    change liftG ((v.1 ≫ fstG) * unitAt (r ≫ b) hrb) (r ≫ b) =
      r ≫ liftG ((u.1 ≫ fstG) * unitAt b hb) b
    rw [huv, comp_unitAt r b hb hrb, comp_liftG, MonObj.comp_mul, Category.assoc]
  equivariant b hb c u v huv := by
    change liftG ((v.1 ≫ fstG) * unitAt b hb) b = c • liftG ((u.1 ≫ fstG) * unitAt b hb) b
    refine homG_ext ?_ ?_
    · rw [liftG_fst, smul_fst, liftG_fst, huv, smul_fst, mul_assoc]
    · rw [liftG_proj, Hom.smul_def, Category.assoc,
        G₀.smul_proj, lift_snd_assoc,
        liftG_proj]

/-- A point of `Hecke_{∅,{1}}^{({1})}` over `𝔽_4`, with `X = 𝔸¹_{𝔽_2}` and `𝒢 = 𝔾_m`. Both torsors
`G₀ = G₁` are trivial, the leg is `t = 1`, and `φ₁` multiplies by `t - 1`, so it does not extend
across the leg. -/
def translationHeckeChain :
    HeckeChain pA Gm N₀ part₁ S where
  leg _ := leg₁
  leg_fst := fun _ =>
    pullback.lift_fst _ _ _
  leg_mem _ _ := by
    rw [Scheme.IdealSheafData.support_top]
    exact fun absurdity => absurdity
  G _ := G₀
  triv := fun _ =>
    lift (toUnit _ ≫ η[Gm]) (snd _ _)
  triv_proj _ := lift_snd _ _
  φ := Fin.cases isoOffTranslation fun l => l.elim0
  φ_triv _ _ := by
    -- the level is empty, so there is nothing to compare
    have : IsEmpty (Over.mk N₀.subschemeι ⊗ Y).left := ⟨fun z => by
      have hz := Set.mem_range_self (f := N₀.subschemeι) ((fst (Over.mk N₀.subschemeι) Y).left z)
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_top] at hz
      exact hz⟩
    refine Over.OverMorphism.ext ?_
    exact isInitialOfIsEmpty.hom_ext _ _

end ChtoucaF4Model

end AlgebraicGeometry

namespace ChtoucaF4Witness

open AlgebraicGeometry
open AlgebraicGeometry.ChtoucaF4Model

/-- The endomorphism of `𝔾_m × Y` that applies `f` to the point `y` and multiplies the
`𝔾_m`-coordinate by `c(y)`: `(g, y) ↦ (g · c(y), f(y))`. -/
def twist
    (c : Y ⟶ Gm) (f : Y ⟶ Y) :
    G₀.tot ⟶ G₀.tot :=
  liftG
    (fstG * (G₀.proj ≫ c))
    (G₀.proj ≫ f)

theorem twist_fst
    (c : Y ⟶ Gm) (f : Y ⟶ Y) :
    twist c f ≫ fstG = fstG * (G₀.proj ≫ c) :=
  liftG_fst _ _

theorem twist_proj
    (c : Y ⟶ Gm) (f : Y ⟶ Y) :
    twist c f ≫ G₀.proj = G₀.proj ≫ f :=
  liftG_proj _ _

theorem comp_twist {T : Over A1}
    (w : T ⟶ G₀.tot) (c : Y ⟶ Gm) (f : Y ⟶ Y) :
    w ≫ twist c f =
      liftG
        ((w ≫ fstG) * (w ≫ G₀.proj ≫ c))
        (w ≫ G₀.proj ≫ f) := by
  rw [twist, comp_liftG, MonObj.comp_mul]

theorem twist_comp_twist
    (c d : Y ⟶ Gm) (f h : Y ⟶ Y) :
    twist c f ≫ twist d h =
      twist (c * (f ≫ d)) (f ≫ h) := by
  have past : ∀ {W : Over A1} (r : Y ⟶ W),
      twist c f ≫ G₀.proj ≫ r = G₀.proj ≫ f ≫ r := by
    intro W r
    rw [← Category.assoc, twist_proj,
      Category.assoc]
  rw [comp_twist, twist_fst, past, past,
    mul_assoc, twist, MonObj.comp_mul]

theorem smul_proj' {T : Over A1}
    (c : T ⟶ Gm) (u : T ⟶ G₀.tot) :
    (c • u) ≫ G₀.proj = u ≫ G₀.proj := by
  rw [Hom.smul_def, Category.assoc,
    G₀.smul_proj,
    lift_snd_assoc]

theorem smul_twist {T : Over A1}
    (c : T ⟶ Gm) (u : T ⟶ G₀.tot)
    (d : Y ⟶ Gm) (f : Y ⟶ Y) :
    (c • u) ≫ twist d f =
      c • (u ≫ twist d f) := by
  have past : ∀ {W : Over A1} (r : Y ⟶ W),
      (c • u) ≫ G₀.proj ≫ r = u ≫ G₀.proj ≫ r := by
    intro W r
    rw [← Category.assoc, smul_proj',
      Category.assoc]
  apply homG_ext
  · rw [comp_twist, comp_twist, liftG_fst, smul_fst, smul_fst,
      liftG_fst, past, mul_assoc]
  · rw [comp_twist, comp_twist, liftG_proj, past,
      smul_proj', liftG_proj]

instance (c : Y ⟶ Gm) (f : Y ⟶ Y) :
    IsModHom Gm (twist c f) where
  smul_hom := by
    -- the action map is the universal instance of `c • u`
    have generic : ModObj.smul (M := Gm) (X := G₀.tot) =
        fst Gm G₀.tot • snd Gm G₀.tot := by
      rw [Hom.smul_def,
        lift_fst_snd,
        Category.id_comp]
    rw [generic, smul_twist, Hom.smul_def, Hom.smul_def,
      ← lift_whiskerLeft, lift_fst_snd, Category.id_comp]
    rfl

theorem isPullback_twist
    (c : Y ⟶ Gm) (f : Y ⟶ Y) :
    IsPullback (twist c f) G₀.proj G₀.proj f := by
  refine IsPullback.of_isLimit' ⟨twist_proj c f⟩
    (PullbackCone.IsLimit.mk _
      (fun s => liftG ((s.fst ≫ fstG) * (s.snd ≫ c)⁻¹) s.snd)
      (fun s => homG_ext ?_ ?_)
      (fun s => liftG_proj _ _)
      (fun s m hfst hsnd => homG_ext ?_ ?_))
  · rw [comp_twist, liftG_fst, liftG_fst,
      ← Category.assoc, liftG_proj,
      inv_mul_cancel_right]
  · rw [comp_twist, liftG_proj,
      ← Category.assoc, liftG_proj]
    exact s.condition.symm
  · rw [liftG_fst, eq_mul_inv_iff_mul_eq, ← hsnd, ← hfst,
      comp_twist, liftG_fst, Category.assoc]
  · rw [liftG_proj]
    exact hsnd

/-- The endomorphism of `(S, G₀)` in `Bun_{𝔾_m}` lying over `f : S ⟶ S` whose map on total spaces
is `twist c ((Over.pullback pA).map f)`. -/
def twistHom (c : Y ⟶ Gm) (f : S ⟶ S) :
    (⟨S, G₀⟩ : Bun pA Gm) ⟶ ⟨S, G₀⟩ where
  base := f
  tot :=
    twist c ((Over.pullback pA).map f)
  isPullback := isPullback_twist c _

/-- The map `1 × Frob_S` on `Y = 𝔸¹_{𝔽_4}`, i.e. the base change of the Frobenius of `S`. -/
abbrev frobY :
    Y ⟶ Y :=
  (Over.pullback pA).map frobS

/-- The canonical descent datum `σ : τG₀ ≅ G₀` on the trivial torsor; it lies over `frobS`. -/
def frobHom :
    (⟨S, G₀⟩ : Bun pA Gm) ⟶ ⟨S, G₀⟩ :=
  twistHom 1 frobS

/-- The automorphism of `(S, G₀)` over `𝟙 S` that multiplies by a section `c` of `𝔾_m` on `Y`. -/
def mulHom (c : Y ⟶ Gm) :
    (⟨S, G₀⟩ : Bun pA Gm) ⟶ ⟨S, G₀⟩ where
  base := 𝟙 S
  tot := twist c (𝟙 Y)
  isPullback := by
    rw [CategoryTheory.Functor.map_id]
    exact isPullback_twist c (𝟙 Y)

theorem twist_one_id :
    twist 1 (𝟙 Y) = 𝟙 G₀.tot := by
  apply homG_ext
  · rw [twist_fst, MonObj.comp_one,
      mul_one, Category.id_comp]
  · rw [twist_proj,
      Category.comp_id, Category.id_comp]

/-- For any `D`, the modification of `G₀` off `D` given by multiplication by a section `c` of
`𝔾_m`; this one is defined on all of `Y`. -/
def mulIsoOff (c : Y ⟶ Gm) (D : Set Y.left) :
    G₀.IsoOff G₀ D where
  app _ _ :=
    { toFun := fun u => ⟨u.1 ≫ twist c (𝟙 Y), by
        rw [Category.assoc, twist_proj,
          Category.comp_id, u.2]⟩
      invFun := fun u => ⟨u.1 ≫ twist c⁻¹ (𝟙 Y), by
        rw [Category.assoc, twist_proj,
          Category.comp_id, u.2]⟩
      left_inv := fun u => Subtype.ext (by
        change (u.1 ≫ twist c (𝟙 Y)) ≫ twist c⁻¹ (𝟙 Y) = u.1
        rw [Category.assoc, twist_comp_twist,
          Category.id_comp, Category.id_comp,
          mul_inv_cancel, twist_one_id, Category.comp_id])
      right_inv := fun u => Subtype.ext (by
        change (u.1 ≫ twist c⁻¹ (𝟙 Y)) ≫ twist c (𝟙 Y) = u.1
        rw [Category.assoc, twist_comp_twist,
          Category.id_comp, Category.id_comp,
          inv_mul_cancel, twist_one_id, Category.comp_id]) }
  natural _ _ _ _ _ _ huv :=
    (congrArg (· ≫ twist c (𝟙 Y)) huv).trans (Category.assoc _ _ _)
  equivariant _ _ _ _ _ huv :=
    (congrArg (· ≫ twist c (𝟙 Y)) huv).trans (smul_twist _ _ _ _)

/-- Composing `eval₂ s t : R[T, T⁻¹] → C` with a ring map `h` gives `eval₂ (h ∘ s) (h t)`. -/
theorem ringHom_comp_eval₂ {C D : Type*}
    [CommRing C] [CommRing D]
    (s : R →+* C) (t : Cˣ) (h : C →+* D) :
    h.comp (LaurentPolynomial.eval₂ s t) =
      LaurentPolynomial.eval₂ (h.comp s)
        (Units.map h.toMonoidHom t) := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial R))
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · simp only [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.eval₂_C,
      Polynomial.toLaurent_C, RingHom.toMonoidHom_eq_coe,
      RingHom.coe_comp, Function.comp_apply]
  · simp only [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.eval₂_T,
      Polynomial.toLaurent_X, RingHom.toMonoidHom_eq_coe,
      RingHom.coe_comp, Function.comp_apply,
      Units.coe_map, MonoidHom.coe_coe, zpow_ofNat, pow_one]

/-- Any morphism into an affine scheme is recovered from the ring map it induces on global
sections. -/
theorem toSpecΓ_map_eq
    {W : Scheme.{0}} {B : CommRingCat.{0}} (f : W ⟶ Spec B) :
    W.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso B).inv ≫ f.appTop) = f := by
  rw [Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The structure map `𝔽_2[t] → Γ(Y)` on global sections. -/
def ringR :
    CommRingCat.of R ⟶ Γ(Y.left, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫
    Y.hom.appTop

/-- The map `𝔽_4 → Γ(Y)` on global sections induced by the projection to `S`. -/
def ringF4 :
    CommRingCat.of F4 ⟶ Γ(Y.left, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫
    (pullback.fst S.hom pA).appTop

/-- For `a ∈ 𝔽_4ˣ`, the ring map `R[T, T⁻¹] → Γ(Y)` sending `T` to the constant `a`. -/
def constRing (a : F4ˣ) :
    CommRingCat.of (LaurentPolynomial R) ⟶ Γ(Y.left, ⊤) :=
  CommRingCat.ofHom
    (LaurentPolynomial.eval₂ ringR.hom
      (Units.map ringF4.hom.toMonoidHom a))

/-- The scheme morphism that underlies the section `constU a`. -/
def constLeft (a : F4ˣ) :
    Y.left ⟶ Spec (.of (LaurentPolynomial R)) :=
  Y.left.toSpecΓ ≫
    Spec.map (constRing a)

theorem constLeft_hom (a : F4ˣ) :
    constLeft a ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))) =
        Y.hom := by
  have scalars :
      CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)) ≫ constRing a =
        ringR := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    simp only [constRing, LaurentPolynomial.algebraMap_apply,
      LaurentPolynomial.eval₂_C, Algebra.algebraMap_self,
      CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply, RingHom.id_apply]
  rw [constLeft, Category.assoc,
    ← Spec.map_comp, scalars]
  exact toSpecΓ_map_eq Y.hom

/-- A unit `a ∈ 𝔽_4ˣ` viewed as a constant section of `𝔾_m` over `Y = 𝔸¹_{𝔽_4}`. -/
def constU (a : F4ˣ) :
    Y ⟶ Gm :=
  Over.homMk (constLeft a) (constLeft_hom a)

theorem frobY_left_hom :
    frobY.left ≫ Y.hom = Y.hom :=
  Over.w frobY

theorem frobY_left_fst :
    frobY.left ≫ pullback.fst S.hom pA =
      pullback.fst S.hom pA ≫ frobS.left := by
  simp only [frobY, Over.pullback_map_left, Over.pullback_obj_left,
    Over.mk_left, Over.mk_hom]
  exact pullback.lift_fst _ _ _

theorem ringR_frobY :
    ringR ≫ frobY.left.appTop = ringR := by
  rw [ringR, Category.assoc,
    ← Scheme.Hom.comp_appTop,
    frobY_left_hom]

theorem ringF4_frobY :
    ringF4 ≫ frobY.left.appTop =
      CommRingCat.ofHom (frobenius F4 2) ≫ ringF4 := by
  simp only [ringF4, Category.assoc,
    ← Scheme.Hom.comp_appTop,
    frobY_left_fst]
  rw [Scheme.Hom.comp_appTop,
    ← Category.assoc,
    ← Category.assoc]
  congr 1
  exact Eq.symm (Scheme.ΓSpecIso_inv_naturality _)

/-- Pulling the constant section `a` back along Frobenius squares it: `Frob^* a = a²`. -/
theorem frobY_constU (a : F4ˣ) :
    frobY ≫ constU a = constU (a ^ 2) := by
  have fixed : frobY.left.appTop.hom.comp ringR.hom = ringR.hom := by
    rw [← CommRingCat.hom_comp,
      ringR_frobY]
  apply Over.OverMorphism.ext
  change frobY.left ≫ constLeft a = constLeft (a ^ 2)
  rw [constLeft, constLeft, ← Category.assoc,
    Scheme.toSpecΓ_naturality, Category.assoc,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  change frobY.left.appTop.hom.comp
    (LaurentPolynomial.eval₂ ringR.hom _) = _
  rw [ringHom_comp_eval₂,
    constRing, CommRingCat.hom_ofHom]
  congr 1
  ext1
  change frobY.left.appTop.hom (ringF4.hom a) =
    ringF4.hom ((a ^ 2 : F4ˣ) : F4)
  rw [← CommRingCat.comp_apply,
    ringF4_frobY, CommRingCat.comp_apply]
  change ringF4.hom (frobenius F4 2 (a : F4)) = _
  rw [frobenius_def,
    Units.val_pow_eq_pow_val]

theorem exists_unit_ne_one :
    ∃ a : F4ˣ, a ≠ 1 := by
  classical
  let := Fintype.ofFinite F4
  have count : Fintype.card F4 = 4 := by
    rw [← Nat.card_eq_fintype_card,
      GaloisField.card 2 2 (by norm_num)]
    norm_num
  have several : 1 < Fintype.card F4ˣ := by
    rw [Fintype.card_units, count]
    norm_num
  haveI : Nontrivial F4ˣ :=
    Fintype.one_lt_card_iff_nontrivial.mp several
  exact exists_ne 1

/-- A chosen unit `ω ≠ 1` of `𝔽_4`. As `𝔽_4ˣ ≅ ℤ/3`, it generates the unit group and is not in
`𝔽_2`. -/
def ω : F4ˣ :=
  exists_unit_ne_one.choose

theorem ω_ne_one : ω ≠ 1 :=
  exists_unit_ne_one.choose_spec

theorem isEmpty_level :
    IsEmpty (Over.mk N₀.subschemeι ⊗ Y).left := by
  constructor
  intro z
  have inside := Set.mem_range_self (f := N₀.subschemeι)
    ((fst (Over.mk N₀.subschemeι) Y).left z)
  rw [Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.support_top] at inside
  exact inside

/-- Since the level `N = ∅` is empty, two morphisms out of `N ×_{𝔽_2} Y` are always equal. -/
theorem level_hom_ext {W : Over A1}
    (u v : Over.mk N₀.subschemeι ⊗ Y ⟶ W) :
    u = v := by
  haveI := isEmpty_level
  apply Over.OverMorphism.ext
  exact isInitialOfIsEmpty.hom_ext _ _

/-- The level structure `ψ = 1` on the trivial torsor, given by the unit section. -/
abbrev unitSec :
    Over.mk N₀.subschemeι ⊗ Y ⟶ G₀.tot :=
  lift (toUnit _ ≫ η[Gm]) (snd _ _)

/-- The descent datum obtained from `σ` by twisting with the constant section `ω⁻¹ · ω²`, which
equals `ω`. -/
def twistedσ :
    (⟨S, G₀⟩ : Bun pA Gm) ⟶ ⟨S, G₀⟩ :=
  twistHom
    ((constU ω)⁻¹ * constU (ω ^ 2))
    frobS

/-- Lang's theorem in the case of `(G₀, σ)`: because `Frob^* ω = ω²`, multiplication by `ω`
intertwines the standard descent datum `σ` with the twisted one `σ'`, i.e. `σ ∘ ω = ω ∘ σ'`. -/
theorem frobHom_mulHom :
    Bun.Hom.tot frobHom ≫
        Bun.Hom.tot (mulHom (constU ω)) =
      Bun.Hom.tot (mulHom (constU ω)) ≫
        Bun.Hom.tot twistedσ := by
  -- both composites are the twist by `ω²` over Frobenius
  have before : twist 1 frobY ≫ twist (constU ω) (𝟙 Y) =
      twist (constU (ω ^ 2)) frobY := by
    rw [twist_comp_twist, frobY_constU,
      one_mul, Category.comp_id]
  have after : twist (constU ω) (𝟙 Y) ≫
        twist ((constU ω)⁻¹ * constU (ω ^ 2)) frobY =
      twist (constU (ω ^ 2)) frobY := by
    rw [twist_comp_twist, Category.id_comp,
      Category.id_comp, mul_inv_cancel_left]
  exact before.trans after.symm

/-- A point of `Cht_{∅,{1}}^{({1})}` over `𝔽_4`, for `𝒢 = 𝔾_m` and `X = 𝔸¹_{𝔽_2}`. Its leg is
`t = 1`, and `G₀ = G₁` is the trivial torsor on `𝔸¹_{𝔽_4}`. The modification `φ₁` is translation by
`t - 1` away from the leg; it has degree one and does not extend over the leg, so this is the
chtouca of the line bundle `𝒪(Γ_{x₁})`. Finally `σ : τG₀ ≅ G₁` is the canonical descent datum over
the Frobenius `x ↦ x²` of `𝔽_4`, which is not `𝟙`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def translationChtouca :
    Chtouca pA Gm N₀ part₁ S frobS where
  toHeckeChain :=
    translationHeckeChain
  σ := frobHom
  σ_base := rfl
  σ_triv := level_hom_ext _ _

/-- The chtouca on the same Hecke point whose descent datum is the twist `σ' = σ · ω⁻¹ω²`. -/
def twistedChtouca :
    Chtouca pA Gm N₀ part₁ S frobS where
  toHeckeChain :=
    translationHeckeChain
  σ := twistedσ
  σ_base := rfl
  σ_triv := level_hom_ext _ _

/-- As `𝔾_m` is commutative, translating by `t - 1` commutes with multiplying by `ω`. -/
theorem translation_comm
    {T : Over A1} (b : T ⟶ Y)
    (hb : Set.range b.left ⊆
      (legGraphLocus part₁ (fun _ => leg₁) 0)ᶜ)
    (u : T ⟶ G₀.tot) (hu : u ≫ G₀.proj = b) :
    liftG ((u ≫ twist (constU ω) (𝟙 Y) ≫ fstG) * unitAt b hb) b =
      liftG ((u ≫ fstG) * unitAt b hb) b ≫
        twist (constU ω) (𝟙 Y) := by
  have expanded :
      liftG ((u ≫ fstG) * unitAt b hb) b ≫
          twist (constU ω) (𝟙 Y) =
        liftG (((u ≫ fstG) * unitAt b hb) * (b ≫ constU ω)) b := by
    rw [comp_twist, Category.comp_id,
      liftG_fst, liftG_proj,
      ← Category.assoc (liftG _ b), liftG_proj]
  rw [expanded, twist_fst, MonObj.comp_mul,
    ← Category.assoc u G₀.proj, hu, mul_right_comm]

/-- Multiplication by the constant unit `ω ≠ 1` of `𝔽_4` on both `G₀` and `G₁`, as an automorphism
of the `𝔽_4`-point `translationHeckeChain` of `Hecke_{∅,{1}}^{({1})}`. Compatibility with the
translation `φ₁` by `t - 1` is the commutativity of `𝔾_m`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def heckeAut :
    translationHeckeChain.Iso translationHeckeChain where
  leg_eq := rfl
  hom _ := mulHom (constU ω)
  base_eq _ := rfl
  hom_triv _ := level_hom_ext _ _
  hom_φ l := by
    have single : l = 0 := Subsingleton.elim _ _
    subst single
    intro T b hb hb' u v huv
    change v.1 = u.1 ≫ twist (constU ω) (𝟙 Y) at huv
    change liftG ((v.1 ≫ fstG) * unitAt b hb') b =
      liftG ((u.1 ≫ fstG) * unitAt b hb) b ≫
        twist (constU ω) (𝟙 Y)
    rw [huv]
    exact translation_comm b hb u.1 u.2

/-- Multiplication by `ω ∈ 𝔽_4ˣ ∖ {1}`, as an isomorphism from `translationChtouca` to
`twistedChtouca` between `𝔽_4`-points of `Cht_{∅,{1}}^{({1})}`; on descent data this is Lang's
theorem.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def chtoucaIso :
    translationChtouca.Iso twistedChtouca where
  toIso := heckeAut
  hom_σ := frobHom_mulHom

/-- A Frobenius-fixed point of `Bun_{𝔾_m,∅}(𝔽_4)`: the trivial torsor on `𝔸¹_{𝔽_4}` together with
the canonical descent datum `σ` over `x ↦ x²`. It corresponds to the trivial `𝔾_m`-torsor on
`𝔸¹_{𝔽_2}`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def frobFixed :
    Bun.WithLevel.FrobeniusFixed pA Gm N₀ S frobS where
  G := G₀
  triv := unitSec
  triv_proj := lift_snd _ _
  σ := frobHom
  σ_base := rfl
  σ_triv := level_hom_ext _ _

/-- The trivial torsor again, its descent datum now being `σ' = σ · ω⁻¹ω²`. -/
def frobFixedTwisted :
    Bun.WithLevel.FrobeniusFixed pA Gm N₀ S frobS where
  G := G₀
  triv := unitSec
  triv_proj := lift_snd _ _
  σ := twistedσ
  σ_base := rfl
  σ_triv := level_hom_ext _ _

/-- An instance of Lang's theorem: the two Frobenius-fixed points `frobFixed` and
`frobFixedTwisted` of `Bun_{𝔾_m,∅}(𝔽_4)` are isomorphic through multiplication by
`ω ∈ 𝔽_4ˣ ∖ {1}`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def frobFixedIso :
    frobFixed.Iso frobFixedTwisted where
  hom := mulHom (constU ω)
  base_eq := rfl
  hom_triv := level_hom_ext _ _
  hom_σ := frobHom_mulHom

/-- A point of `Cht_{∅,{1},ω=0}^{({1})}` over `𝔽_4`, where `𝒢 = 𝔾_m` on `𝔸¹_{𝔽_2}`
(Proposition 2.6 d). Its leg is `t = 1`, both `G₀` and `G₁` are the trivial torsor, `σ` is the
canonical datum over the Frobenius of `𝔽_4`, and `φ₁ : G₀ ≅ G₁` multiplies by
`ω ∈ 𝔽_4ˣ ∖ {1}`; since this is defined everywhere, it serves as its own extension.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def boundZeroChtouca :
    Chtouca.BoundZero pA Gm N₀ part₁ S frobS where
  leg _ := leg₁
  leg_fst _ :=
    pullback.lift_fst _ _ _
  leg_mem :=
    translationHeckeChain.leg_mem
  G _ := G₀
  triv _ := unitSec
  triv_proj _ := lift_snd _ _
  φ _ := mulIsoOff (constU ω) _
  φ_triv _ _ := level_hom_ext _ _
  σ := frobHom
  σ_base := rfl
  σ_triv := level_hom_ext _ _
  ext _ := mulIsoOff (constU ω) ∅
  ext_app _ _ _ _ _ _ := rfl

/-- The variant of `boundZeroChtouca` whose descent datum is the twisted one, `σ'`. -/
def boundZeroTwisted :
    Chtouca.BoundZero pA Gm N₀ part₁ S frobS where
  leg _ := leg₁
  leg_fst _ :=
    pullback.lift_fst _ _ _
  leg_mem :=
    translationHeckeChain.leg_mem
  G _ := G₀
  triv _ := unitSec
  triv_proj _ := lift_snd _ _
  φ _ := mulIsoOff (constU ω) _
  φ_triv _ _ := level_hom_ext _ _
  σ := twistedσ
  σ_base := rfl
  σ_triv := level_hom_ext _ _
  ext _ := mulIsoOff (constU ω) ∅
  ext_app _ _ _ _ _ _ := rfl

theorem boundZeroChtouca_leg :
    boundZeroChtouca.leg =
      fun _ => leg₁ :=
  rfl

theorem boundZeroTwisted_leg :
    boundZeroTwisted.leg =
      fun _ => leg₁ :=
  rfl

/-- Lang's theorem for `ω = 0` chtoucas: multiplying `G₀` and `G₁` by `ω ∈ 𝔽_4ˣ ∖ {1}` gives an
isomorphism `boundZeroChtouca ≅ boundZeroTwisted`, compatible with `φ₁` and with the extension
of `φ₁`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def boundZeroIso :
    boundZeroChtouca.Iso boundZeroTwisted where
  leg_eq :=
    Eq.trans boundZeroChtouca_leg (Eq.symm boundZeroTwisted_leg)
  hom _ := mulHom (constU ω)
  base_eq _ := rfl
  hom_triv _ := level_hom_ext _ _
  hom_φ _ _ _ _ _ a b hab := by
    change b.1 = a.1 ≫ twist (constU ω) (𝟙 Y) at hab
    exact congrArg (· ≫ twist (constU ω) (𝟙 Y)) hab
  hom_σ := frobHom_mulHom
  hom_ext _ _ _ _ a b hab := by
    change b.1 = a.1 ≫ twist (constU ω) (𝟙 Y) at hab
    exact congrArg (· ≫ twist (constU ω) (𝟙 Y)) hab

/-- The coordinate `t`, as a global function on `X = 𝔸¹_{𝔽_2}`. -/
def tA : Γ(A1, ⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv.hom Polynomial.X

/-- The closed subscheme `N₁ = V(t²)` of `𝔸¹_{𝔽_2}`, used as a level; the point `t = 0` lies on
it, so it is not empty. -/
def N₁ : A1.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span {tA ^ 2})

/-- Restriction of polynomials to the level, `𝔽_2[t] → Γ(N₁)`. -/
def ringN :
    CommRingCat.of R ⟶ Γ(N₁.subscheme, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫
    N₁.subschemeι.appTop

theorem ringN_sq :
    ringN.hom (Polynomial.X ^ 2) = 0 := by
  -- restricting from `⊤` to `⊤` does nothing
  have whole : (A1.presheaf.map (homOfLE (le_top : (⊤ : A1.Opens) ≤ ⊤)).op).hom (tA ^ 2) =
      tA ^ 2 := by
    have same : homOfLE (le_top : (⊤ : A1.Opens) ≤ ⊤) = 𝟙 _ := rfl
    rw [same, op_id, CategoryTheory.Functor.map_id,
      CommRingCat.hom_id, RingHom.id_apply]
  -- so `t²` lies in the ideal cutting out `N₁`
  have killed : tA ^ 2 ∈ RingHom.ker (N₁.subschemeι.app (⟨⊤, isAffineOpen_top A1⟩ :
      A1.affineOpens)).hom := by
    rw [Scheme.IdealSheafData.ker_subschemeι_app,
      N₁, Scheme.IdealSheafData.ofIdealTop_ideal]
    rw [← whole]
    exact Ideal.mem_map_of_mem _
      (Ideal.subset_span rfl)
  rw [RingHom.mem_ker] at killed
  rw [ringN, CommRingCat.hom_comp,
    RingHom.comp_apply, map_pow]
  exact killed

/-- The unit `1 + t` of `Γ(N₁)`, with inverse `1 - t` because `t² = 0` there. -/
def unitN : Γ(N₁.subscheme, ⊤)ˣ :=
  (IsUnit.of_mul_eq_one
    (a := 1 + ringN.hom Polynomial.X)
    (1 - ringN.hom Polynomial.X) (by
      have hsq : ringN.hom Polynomial.X ^ 2 = 0 := by
        simpa only [map_pow] using ringN_sq
      linear_combination -hsq)).unit

/-- The element of `G(𝒪_{N₁}) = 𝒢(N₁)` given by the unit `1 + t`, a section of `𝔾_m` over `N₁`
different from `1`. -/
def ν :
    Over.mk N₁.subschemeι ⟶ Gm :=
  Over.homMk
    (N₁.subscheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (LaurentPolynomial.eval₂ ringN.hom unitN)))
    (by
      have scalars : CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)) ≫
          CommRingCat.ofHom
            (LaurentPolynomial.eval₂ ringN.hom unitN) =
          ringN := by
        refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
        simp only [LaurentPolynomial.algebraMap_apply,
          LaurentPolynomial.eval₂_C, Algebra.algebraMap_self,
          CommRingCat.hom_comp, CommRingCat.hom_ofHom,
          RingHom.comp_apply, RingHom.id_apply]
      exact (Category.assoc _ _ _).trans
        ((congrArg (N₁.subscheme.toSpecΓ ≫ ·)
          ((Spec.map_comp _ _).symm.trans
            (congrArg Spec.map scalars))).trans
          (toSpecΓ_map_eq N₁.subschemeι)))

/-- Over `N₁ ×_{𝔽_2} 𝔸¹_{𝔽_4}`, the trivialisation `ψ = 1 + t` of the trivial torsor. -/
abbrev levelSec :
    Over.mk N₁.subschemeι ⊗ Y ⟶ G₀.tot :=
  liftG (fst _ _ ≫ ν) (snd _ _)

/-- A Frobenius-fixed point of `Bun_{𝔾_m,N₁}(𝔽_4)`, where the level `N₁ = V(t²)` is non-empty. The
torsor is trivial, `σ` is the canonical descent datum over `x ↦ x²`, and the level structure is
`ψ = 1 + t`; Frobenius preserves `ψ`, as it acts only on `𝔽_4` and the coefficients of `1 + t` are
in `𝔽_2`. This point differs from the one with `ψ = 1`: isomorphisms between them would be given by
units of `𝔽_4[t]`, which are constants, and no constant takes `1` to `1 + t` modulo `t²`.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def frobFixedLevel :
    Bun.WithLevel.FrobeniusFixed pA Gm N₁ S frobS where
  G := G₀
  triv := levelSec
  triv_proj := liftG_proj _ _
  σ := frobHom
  σ_base := rfl
  σ_triv := by
    change levelSec ≫ twist 1 frobY =
      _ ◁ frobY ≫ levelSec
    refine homG_ext ?_ ?_
    -- the component in `𝔾_m`
    · rw [comp_twist, liftG_fst, liftG_fst,
        MonObj.comp_one, MonObj.comp_one,
        mul_one, Category.assoc, liftG_fst,
        whiskerLeft_fst_assoc]
    -- the component in `Y`
    · rw [comp_twist, liftG_proj, Category.assoc,
        liftG_proj, whiskerLeft_snd,
        ← Category.assoc, liftG_proj]

/-- The partition of the empty set of legs into a single block. -/
abbrev part₀ : Fin 0 → Fin 1 :=
  fun j => j.elim0

/-- The `ω = 0` chtouca without legs that Proposition 2.6 d) attaches to `frobFixedLevel`, at the
level `N₁ = V(t²)`. Here `G₀ = G₁` is trivial, `ψ₀ = ψ₁ = 1 + t`, `φ₁ = id` and `σ` is the canonical
descent datum. Thus the conditions `φ_triv` and `σ_triv` are met by a level structure `ψ ≠ 1` on a
level that is not empty.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def levelChtouca :
    Chtouca.BoundZero pA Gm N₁ part₀ S frobS :=
  frobFixedLevel.toChtouca
    ⟨fun j => j.elim0, fun j => j.elim0⟩

/-- The translate of `levelChtouca` by `1 + t ∈ 𝒢(N₁)`, which replaces each level structure `ψ_j`
by `(1 + t) ψ_j`.
Catalogue: nt-con-g-o-n-action-on-the-chtouca-stack. -/
def levelChtoucaSmul :
    Chtouca pA Gm N₁ part₀ S frobS :=
  ν • levelChtouca.toChtouca

end ChtoucaF4Witness
