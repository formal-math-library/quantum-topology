/-
Tests for the categories of finite nets, defects and sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.FieldTheoryResults.ConformalNets.Basic.Witnesses.DiagonalSectors
import Canon.ConformalNet.MuIndex.Sanity
import Canon.ConformalNet.Defect.Sanity
import Canon.Models.ConformalNet.ConstantDefect
import Canon.Models.ConformalNet.SmallDefects
import Canon.Models.FurtherNotions.ConformalNets.MixedDefect
import Canon.Lemmas.ConformalNet.LineTensor
import Canon.Lemmas.ConformalNet.TrivialEnds
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantFinite
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteNet
import Canon.Lemmas.FurtherNotions.FockNet.Dualizable
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AdjunctionBundles
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DefectModels
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IrreducibleSectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationParts
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet

/-!
# Tests for the three categories

* The trivial net and the diagonal operators are finite conformal nets; the transposed matrices
  are none. The functions on a countable set are one exactly when the set is finite. On Fock space
  there is one in which smaller intervals have smaller algebras.
* Finite conformal nets are closed under finite direct sums, and an irreducible conformal net is
  finite exactly when its μ-index is.
* Every finite conformal net has its identity defect, and two defects have a direct sum. The
  diagonal operators are a defect from the trivial net to themselves, so the two nets of a defect
  need not be isomorphic.
* The counit and the unit of the duality between a finite conformal net and its opposite are
  defects. Between trivial nets a functor is a defect exactly when it is constant.
* Every defect has a vacuum sector. The defect below acts: its automorphisms need not lift to the
  sector. Between commutative defects of trivial nets an irreducible sector is a line; the diagonal
  operators have four of them to themselves.
* Nets, defects and sectors form symmetric monoidal categories under the tensor product.
* The trivial net has only the identity as automorphism and is not isomorphic to the diagonal
  operators, which have the exchange of the entries as a second automorphism.
* Isomorphisms of defects over identities are the isomorphisms of defects over fixed nets; the
  exchange of the entries does not lie over a pair of different automorphisms of the identity
  defect; isomorphisms of nets lift to their identity defects.
* Defects and isomorphisms of their nets can be pulled back, and a pulled back defect is a defect.
  So can sectors, along isomorphisms of the nets and of both defects.
* A bicoloured net without locality is no defect, and the scalars on a space that is not separable
  are no finite conformal net.
* A sector can have different defects above and below; the exchange of its two coordinates lies
  over the exchange above and the identity below, which is not so for the identity map.
* Morphisms of sectors over identities are the intertwiners; they compose as maps and need not be
  invertible.
* Isomorphisms of defects commute with the reversal of a bicoloured interval, and agree on white
  and black intervals for the identity defect of the diagonal operators.
* The space of a sector, or of an algebra of a defect, is not the one with an uncountable
  orthonormal basis.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.BasicTests

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet ConformalNet.SmallNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The trivial net as a finite conformal net. -/
def trivialFiniteNet : FiniteNet :=
  ⟨Net.trivial, AxiomsTests.isConformal_trivial, MuIndexTests.isFinite_trivial⟩

/-- **A real example with two summands.** The diagonal operators as a finite conformal net. -/
def twoPointFiniteNet : FiniteNet :=
  ⟨twoPointNet, AxiomsTests.isConformal_twoPointNet, MuIndexTests.isFinite_twoPointNet⟩

/-- The transposed matrices are the net of no finite conformal net. -/
theorem net_ne_transposeNet (A : FiniteNet) : A.net ≠ transposeNet := fun h =>
  MuIndexTests.not_isFinite_transposeNet (h ▸ A.isFinite)

/-- The trivial net has no automorphism but the identity. -/
theorem netIso_trivial_eq_id (α : NetIso Net.trivial Net.trivial) :
    α = NetIso.id Net.trivial := by
  refine NetIso.ext fun I x => ?_
  show (α.hom I).toStarAlgHom x = x
  have h := (map_smul (α.hom I).toStarAlgHom (NetTests.value x) 1).trans
    (congrArg (NetTests.value x • ·) (map_one (α.hom I).toStarAlgHom))
  exact ((congrArg (α.hom I).toStarAlgHom (NetTests.smul_value x).symm).trans h).trans
    (NetTests.smul_value x)

/-- The exchange of the entries as an automorphism of the diagonal operators. -/
def exchangeIso : NetIso twoPointNet twoPointNet where
  hom _ :=
    { toStarAlgHom :=
        { toFun := Plane.diagPower true
          map_one' := Plane.diagPower_one _
          map_mul' := Plane.diagPower_mul _
          map_zero' := map_zero _
          map_add' := map_add _
          commutes' := fun c => Subtype.ext (AlgHomClass.commutes (Plane.power true) c)
          map_star' := Plane.diagPower_star _ }
      isNormal := Plane.isNormalMap_diagPower _ }
  bijective _ := ⟨Plane.diagPower_injective _, SmallNets.diagPower_surjective _⟩
  natural _ _ := rfl

/-- **It is not the identity.** -/
theorem exchangeIso_ne_id : exchangeIso ≠ NetIso.id twoPointNet := fun h =>
  Plane.swap_first_ne (congrArg Subtype.val (congrArg
    (fun α : NetIso twoPointNet twoPointNet =>
      α.hom ⟨0, 1, one_pos⟩ ⟨Plane.first, Plane.first_mem_diag⟩) h))

/-- The trivial net and the diagonal operators are not isomorphic. -/
theorem isEmpty_trivial_twoPoint : IsEmpty (NetIso Net.trivial twoPointNet) := ⟨fun α => by
  let I : Interval := ⟨0, 1, one_pos⟩
  obtain ⟨x, hx⟩ := (α.bijective I).2 ⟨Plane.first, Plane.first_mem_diag⟩
  refine first_ne_smul_one (NetTests.value x) ?_
  have h := (map_smul (α.hom I).toStarAlgHom (NetTests.value x) 1).trans
    (congrArg (NetTests.value x • ·) (map_one (α.hom I).toStarAlgHom))
  exact congrArg Subtype.val
    (hx.symm.trans ((congrArg (α.hom I).toStarAlgHom (NetTests.smul_value x).symm).trans h))⟩

/-- An isomorphism of nets commutes with the reversal of an interval. -/
theorem hom_flip (A B : Net) (α : NetIso A B) (I : Interval) (x : (A.alg I).Elements) :
    α.hom I.reverse (A.map I.flip x) = B.map I.flip (α.hom I x) := α.natural I.flip x

variable {A A' B B' : Net}

/-- **Over identities the isomorphisms of defects are those over fixed nets.** -/
theorem exists_iso_iff (D E : BicolouredNet A B)
    (f : ∀ I, NormalStarAlgHom (D.alg I).alg (E.alg I).alg) :
    (∃ δ : DefectIsoOver (NetIso.id A) (NetIso.id B) D E, δ.hom = f) ↔
      ∃ α : BicolouredNet.Iso D E, α.hom = f :=
  ⟨fun ⟨δ, h⟩ => ⟨⟨δ.hom, δ.bijective, δ.natural, δ.natural_white, δ.natural_black⟩, h⟩,
    fun ⟨α, h⟩ => ⟨⟨α.hom, α.bijective, α.natural, α.natural_white, α.natural_black⟩, h⟩⟩

/-- **An isomorphism of nets lifts to the identity defects**, over itself on both sides. -/
theorem exists_over_identity (α : NetIso A A') :
    ∃ δ : DefectIsoOver α α (BicolouredNet.identity A) (BicolouredNet.identity A'),
      ∀ I x, δ.hom I x = α.hom I.oriented x :=
  ⟨⟨fun I => α.hom I.oriented, fun I => α.bijective I.oriented,
    fun f x => α.natural f.oriented x, fun _ x => α.natural _ x, fun _ x => α.natural _ x⟩,
    fun _ _ => rfl⟩

/-- **The two sides are told apart.** No isomorphism of the identity defect of the diagonal
operators is the exchange on white intervals and the identity on black ones. -/
theorem isEmpty_over_exchange_id :
    IsEmpty (DefectIsoOver exchangeIso (NetIso.id twoPointNet)
      (BicolouredNet.identity twoPointNet) (BicolouredNet.identity twoPointNet)) := ⟨fun δ => by
  let I : BiInterval := BiInterval.standard
  let K : Interval := ⟨-1, -1 / 2, by norm_num⟩
  let L : Interval := ⟨1 / 2, 1, by norm_num⟩
  let g : BiInterval.WhiteEmb K I :=
    BiInterval.WhiteEmb.incl (by norm_num [I, K, BiInterval.standard]) (by norm_num [K])
  let g' : BiInterval.BlackEmb L I :=
    BiInterval.BlackEmb.incl (by norm_num [L]) (by norm_num [I, L, BiInterval.standard])
  let x : (twoPointNet.alg K).Elements := ⟨Plane.first, Plane.first_mem_diag⟩
  have hw := δ.natural_white g x
  have hb := δ.natural_black g' x
  exact Plane.swap_first_ne (congrArg Subtype.val (hw.symm.trans hb))⟩

/-- **Defects pull back along isomorphisms of the nets.** -/
theorem exists_pullback (α : NetIso A A') (β : NetIso B B') (D' : BicolouredNet A' B') :
    ∃ D : BicolouredNet A B, ∃ δ : DefectIsoOver α β D D',
      D.alg = D'.alg ∧ ∀ I x, HEq (δ.hom I x) x := by
  refine ⟨{ alg := D'.alg
            map := D'.map
            white := fun {K _} g => (D'.white g).comp
              (α.hom K).toStarAlgHom.toAlgHom.toLinearMap
            black := fun {K _} g => (D'.black g).comp
              (β.hom K).toStarAlgHom.toAlgHom.toLinearMap
            map_oriented := D'.map_oriented
            white_oriented := fun {K _} g =>
              ⟨(congrArg _ (map_one (α.hom K).toStarAlgHom)).trans (D'.white_oriented g).map_one,
                fun x => (congrArg _ (map_star (α.hom K).toStarAlgHom x)).trans
                  ((D'.white_oriented g).map_star _),
                fun h x y => (congrArg _ (map_mul (α.hom K).toStarAlgHom x y)).trans
                  ((D'.white_oriented g).map_mul h _ _),
                fun h x y => (congrArg _ (map_mul (α.hom K).toStarAlgHom x y)).trans
                  ((D'.white_oriented g).map_mul_rev h _ _),
                IsNormalMap.comp (D'.white_oriented g).normal (α.hom K)⟩
            black_oriented := fun {K _} g =>
              ⟨(congrArg _ (map_one (β.hom K).toStarAlgHom)).trans (D'.black_oriented g).map_one,
                fun x => (congrArg _ (map_star (β.hom K).toStarAlgHom x)).trans
                  ((D'.black_oriented g).map_star _),
                fun h x y => (congrArg _ (map_mul (β.hom K).toStarAlgHom x y)).trans
                  ((D'.black_oriented g).map_mul h _ _),
                fun h x y => (congrArg _ (map_mul (β.hom K).toStarAlgHom x y)).trans
                  ((D'.black_oriented g).map_mul_rev h _ _),
                IsNormalMap.comp (D'.black_oriented g).normal (β.hom K)⟩
            map_injective := D'.map_injective
            map_id := D'.map_id
            map_comp := D'.map_comp
            white_comp := fun g f x =>
              (D'.white_comp g f _).trans (congrArg (D'.white g) (α.natural f x).symm)
            black_comp := fun g f x =>
              (D'.black_comp g f _).trans (congrArg (D'.black g) (β.natural f x).symm)
            map_white := fun f g x => D'.map_white f g _
            map_black := fun f g x => D'.map_black f g _ },
    ⟨fun I => NormalStarAlgHom.id (D'.alg I).alg, fun _ => Function.bijective_id,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl, fun _ _ => HEq.rfl⟩

/-- **Isomorphisms over isomorphisms of the nets are isomorphisms over fixed nets.** Those from a
defect to `D'` over `α` and `β` are those from it to `P`, which is `D'` carried back along `α` and
`β`. -/
theorem exists_iso_pullback (α : NetIso A A') (β : NetIso B B') (D' : BicolouredNet A' B') :
    ∃ P : BicolouredNet A B, ∃ π : DefectIsoOver α β P D', ∀ (D : BicolouredNet A B)
      (f : ∀ I, NormalStarAlgHom (D.alg I).alg (P.alg I).alg),
        (∃ δ : DefectIsoOver α β D D', ∀ I x, δ.hom I x = π.hom I (f I x)) ↔
          ∃ ε : BicolouredNet.Iso D P, ε.hom = f := by
  obtain ⟨P, π, -, -⟩ := exists_pullback α β D'
  refine ⟨P, π, fun D f => ⟨?_, ?_⟩⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨⟨f, fun I => ⟨fun x y h => (δ.bijective I).1 ?_, fun y => ?_⟩,
      fun {I J} k x => (π.bijective J).1 ?_, fun {K I} g x => (π.bijective I).1 ?_,
      fun {K I} g x => (π.bijective I).1 ?_⟩, rfl⟩
    · exact (hδ I x).trans ((congrArg (π.hom I) h).trans (hδ I y).symm)
    · obtain ⟨x, hx⟩ := (δ.bijective I).2 (π.hom I y)
      exact ⟨x, (π.bijective I).1 ((hδ I x).symm.trans hx)⟩
    · exact (hδ J _).symm.trans ((δ.natural k x).trans
        ((congrArg (D'.map k) (hδ I x)).trans (π.natural k _).symm))
    · exact (hδ I _).symm.trans ((δ.natural_white g x).trans (π.natural_white g x).symm)
    · exact (hδ I _).symm.trans ((δ.natural_black g x).trans (π.natural_black g x).symm)
  · rintro ⟨ε, rfl⟩
    exact ⟨⟨fun I => (π.hom I).comp (ε.hom I), fun I => (π.bijective I).comp (ε.bijective I),
      fun k x => (congrArg (π.hom _) (ε.natural k x)).trans (π.natural k _),
      fun g x => (congrArg (π.hom _) (ε.natural_white g x)).trans (π.natural_white g x),
      fun g x => (congrArg (π.hom _) (ε.natural_black g x)).trans (π.natural_black g x)⟩,
      fun _ _ => rfl⟩

/-- All operators of the plane, which have white intervals not commuting with bicoloured ones,
are the functor of no defect. -/
theorem defect_net_ne_planeNet (A B : FiniteNet) (D : Defect A B) :
    ¬ (A.net = twoPointNet ∧ B.net = twoPointNet ∧ HEq D.net SmallExamples.planeNet) := by
  obtain ⟨_, hA, fA⟩ := A
  obtain ⟨_, hB, fB⟩ := B
  obtain ⟨net, hD, hs⟩ := D
  rintro ⟨rfl, rfl, h⟩
  obtain rfl : net = SmallExamples.planeNet := eq_of_heq h
  exact SmallExamples.not_isDefect_planeNet hD

/-- The scalars on a space that is not separable are the net of no finite conformal net. -/
theorem net_ne_wideNet (A : FiniteNet) : A.net ≠ wideNet := fun h =>
  AxiomsTests.not_isConformal_wideNet (h ▸ A.isConformal)

/-- The identity defect of the trivial net as a defect between finite nets. -/
def trivialDefect : Defect trivialFiniteNet trivialFiniteNet :=
  ⟨BicolouredNet.identity Net.trivial, DefectTests.isDefect_identity_trivial,
    fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)⟩

/-- The object of the category of defects that it gives. -/
def trivialDefectObj : DefectObj := ⟨trivialFiniteNet, trivialFiniteNet, trivialDefect⟩

/-- Both ends of it are the trivial net. -/
theorem srcFunctor_trivialDefectObj :
    DefectObj.srcFunctor.obj trivialDefectObj = trivialFiniteNet ∧
      DefectObj.tgtFunctor.obj trivialDefectObj = trivialFiniteNet := ⟨rfl, rfl⟩

/-- The line as a sector between identity defects of the trivial net. -/
def trivialSectorObj : SectorObj :=
  ⟨trivialFiniteNet, trivialFiniteNet, trivialDefect, trivialDefect,
    ⟨Constant.lineSector ℂ, inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)⟩⟩

/-- Both defects of it are the trivial one. -/
theorem upperFunctor_trivialSectorObj :
    SectorObj.upperFunctor.obj trivialSectorObj = trivialDefectObj ∧
      SectorObj.lowerFunctor.obj trivialSectorObj = trivialDefectObj := ⟨rfl, rfl⟩

/-- **Over identities the morphisms of defects are the isomorphisms over fixed nets.** -/
theorem exists_defectHom_iff {A B : FiniteNet} (D E : Defect A B)
    (f : ∀ I, NormalStarAlgHom (D.net.alg I).alg (E.net.alg I).alg) :
    (∃ δ : DefectHom ⟨A, B, D⟩ ⟨A, B, E⟩,
      δ.src = NetIso.id A.net ∧ δ.tgt = NetIso.id B.net ∧ δ.iso.hom = f) ↔
      ∃ α : BicolouredNet.Iso D.net E.net, α.hom = f := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨α, β, δ⟩, rfl, rfl, rfl⟩
    exact (exists_iso_iff D.net E.net δ.hom).1 ⟨δ, rfl⟩
  · obtain ⟨δ, hδ⟩ := (exists_iso_iff D.net E.net f).2 h
    exact ⟨⟨NetIso.id A.net, NetIso.id B.net, δ⟩, rfl, rfl, hδ⟩

/-- **Over identities the morphisms of sectors are the intertwiners.** -/
theorem exists_sectorHom_iff {A B : FiniteNet} {D E : Defect A B} (H K : DefectSector D E)
    (T : H.sector.space →L[ℂ] K.sector.space) :
    (∃ f : SectorHom ⟨A, B, D, E, H⟩ ⟨A, B, D, E, K⟩,
      f.src = NetIso.id A.net ∧ f.tgt = NetIso.id B.net ∧
        (∀ I x, f.upper.hom I x = x) ∧ (∀ I x, f.lower.hom I x = x) ∧ f.toCLM = T) ↔
      ∃ f : ConformalNet.Sector.Hom H.sector K.sector, f.toCLM = T := by
  constructor
  · rintro ⟨f, hs, ht, hu, hl, rfl⟩
    refine ⟨⟨f.toCLM, fun J h x => ?_, fun J h x => ?_, fun I h x => ?_, fun I h x => ?_⟩, rfl⟩
    · exact (f.comm_white J h x).trans (by rw [hs]; rfl)
    · exact (f.comm_black J h x).trans (by rw [ht]; rfl)
    · exact (f.comm_upper I h x).trans (by rw [hu])
    · exact (f.comm_lower I h x).trans (by rw [hl])
  · rintro ⟨f, rfl⟩
    exact ⟨⟨NetIso.id A.net, NetIso.id B.net, DefectIsoOver.id D.net, DefectIsoOver.id E.net,
      f.toCLM, f.comm_white, f.comm_black, f.comm_upper, f.comm_lower⟩,
      rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

/-- Morphisms of sectors compose as maps. -/
theorem comp_apply {H K L : SectorObj} (f : H ⟶ K) (g : K ⟶ L) (v : H.sector.sector.space) :
    (f ≫ g).toCLM v = g.toCLM (f.toCLM v) := rfl

/-- **Sectors form no groupoid**: the zero endomorphism of the line is not invertible. -/
theorem exists_not_isIso : ∃ f : trivialSectorObj ⟶ trivialSectorObj, ¬ IsIso f := by
  refine ⟨⟨NetIso.id _, NetIso.id _, DefectIsoOver.id _, DefectIsoOver.id _, 0,
    fun J h x => ?_, fun J h x => ?_, fun I h x => ?_, fun I h x => ?_⟩, fun h => ?_⟩
  any_goals exact (ContinuousLinearMap.zero_comp _).trans (ContinuousLinearMap.comp_zero _).symm
  obtain ⟨g, hg, -⟩ := h.out
  have h1 : g.toCLM ((0 : ℂ →L[ℂ] ℂ) (1 : ℂ)) = (1 : ℂ) :=
    congrArg (fun q : trivialSectorObj ⟶ trivialSectorObj => q.toCLM (1 : ℂ)) hg
  exact (zero_ne_one : (0 : ℂ) ≠ 1) ((map_zero g.toCLM).symm.trans h1)

/-- **A pulled back defect is a defect.** -/
theorem exists_defect_pullback {A A' B B' : FiniteNet} (α : NetIso A.net A'.net)
    (β : NetIso B.net B'.net) (D' : Defect A' B') :
    ∃ D : Defect A B, Nonempty (DefectIsoOver α β D.net D'.net) := by
  obtain ⟨α', -, hα⟩ := α.exists_inverse
  obtain ⟨β', -, hβ⟩ := β.exists_inverse
  have hw : ∀ K y, α.hom K (α'.hom K y) = y := fun K y =>
    congrArg (fun γ : NetIso A'.net A'.net => γ.hom K y) hα
  have hb : ∀ K y, β.hom K (β'.hom K y) = y := fun K y =>
    congrArg (fun γ : NetIso B'.net B'.net => γ.hom K y) hβ
  obtain ⟨D, δ, halg, hδ⟩ := exists_pullback α β D'.net
  obtain ⟨alg, map, white, black, _, _, _, _, _, _, _, _, _, _⟩ := D
  obtain rfl : alg = D'.net.alg := halg
  have hid : ∀ I x, δ.hom I x = x := fun I x => eq_of_heq (hδ I x)
  have hm : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, map f x = D'.net.map f x :=
    fun f x => by simpa only [hid] using δ.natural f x
  have hwh : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) x,
      white g x = D'.net.white g (α.hom K x) :=
    fun g x => by simpa only [hid] using δ.natural_white g x
  have hbl : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) x,
      black g x = D'.net.black g (β.hom K x) :=
    fun g x => by simpa only [hid] using δ.natural_black g x
  refine ⟨⟨_, ?_, D'.separable⟩, ⟨δ⟩⟩
  have h := D'.isDefect
  constructor
  · intro I J K f g hd x y
    simp only [hm, hwh]
    exact h.locality_white f g hd _ _
  · intro I J K f g hd x y
    simp only [hm, hbl]
    exact h.locality_black f g hd _ _
  · intro K L J f g hd x y
    simp only [hwh]
    exact h.locality_white_white f g hd _ _
  · intro K L J f g hd x y
    simp only [hbl]
    exact h.locality_black_black f g hd _ _
  · intro K L J f g x y
    simp only [hwh, hbl]
    exact h.locality_white_black f g _ _
  · intro I J K f g hc
    simp only [hm]
    exact h.additivity f g hc
  · intro I K L f g hc
    convert h.additivity_white f g hc using 2
    congr 1
    · simp only [hm]
    · ext z
      simp only [Set.mem_range, hwh]
      exact ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨α'.hom L y, by rw [hw]; exact hy⟩⟩
  · intro I K L f g hc
    convert h.additivity_black f g hc using 2
    congr 1
    · simp only [hm]
    · ext z
      simp only [Set.mem_range, hbl]
      exact ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨β'.hom L y, by rw [hb]; exact hy⟩⟩
  · intro I m h1 h2 hp
    obtain ⟨S, Φ, hn, hs, ht⟩ := h.vacuumSectorLo I h1 h2 hp
    refine ⟨S, Φ.comp (α.hom _).toStarAlgHom, IsNormalMap.comp hn (α.hom _), fun x => ?_,
      fun x => ?_⟩
    · show Φ (α.hom _ (A.net.map _ x)) = S.rep (white _ x)
      rw [α.natural, hs, hwh]
    · show Φ (α.hom _ (A.net.map _ x)) = (S.right (white _ x)).unop
      rw [α.natural, ht, hwh]
  · intro I m h1 h2 hp
    obtain ⟨S, Φ, hn, hs, ht⟩ := h.vacuumSectorHi I h1 h2 hp
    refine ⟨S, Φ.comp (β.hom _).toStarAlgHom, IsNormalMap.comp hn (β.hom _), fun x => ?_,
      fun x => ?_⟩
    · show Φ (β.hom _ (B.net.map _ x)) = S.rep (black _ x)
      rw [β.natural, hs, hbl]
    · show Φ (β.hom _ (B.net.map _ x)) = (S.right (black _ x)).unop
      rw [β.natural, ht, hbl]

/-- **A sector pulls back along isomorphisms of the nets and of both defects.** -/
theorem exists_sector_pullback {A B : FiniteNet} {D E : Defect A B} (K : SectorObj)
    (f : (⟨A, B, D⟩ : DefectObj) ⟶ SectorObj.upperFunctor.obj K)
    (g : (⟨A, B, E⟩ : DefectObj) ⟶ SectorObj.lowerFunctor.obj K)
    (hs : f.src = g.src) (ht : f.tgt = g.tgt) :
    ∃ (H : DefectSector D E) (φ : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ K), IsIso φ ∧
      SectorObj.upperFunctor.map φ = f ∧ SectorObj.lowerFunctor.map φ = g := by
  obtain ⟨α, β, δ⟩ := f
  obtain ⟨α', β', ε⟩ := g
  obtain rfl : α = α' := hs
  obtain rfl : β = β' := ht
  let S := K.sector.sector
  let T : ConformalNet.Sector D.net E.net :=
    { space := S.space
      white := fun J h => (S.white J h).comp (α.hom J).toStarAlgHom
      black := fun J h => (S.black J h).comp (β.hom J).toStarAlgHom
      upper := fun I h => (S.upper I h).comp (δ.hom I).toStarAlgHom
      lower := fun I h => (S.lower I h).comp (ε.hom I).toStarAlgHom
      white_normal := fun J h => isNormalMap_comp (φ := fun x => (α.hom J).toStarAlgHom x)
        (α.hom J).isNormal (S.white_normal J h)
      black_normal := fun J h => isNormalMap_comp (φ := fun x => (β.hom J).toStarAlgHom x)
        (β.hom J).isNormal (S.black_normal J h)
      upper_normal := fun I h => isNormalMap_comp (φ := fun x => (δ.hom I).toStarAlgHom x)
        (δ.hom I).isNormal (S.upper_normal I h)
      lower_normal := fun I h => isNormalMap_comp (φ := fun x => (ε.hom I).toStarAlgHom x)
        (ε.hom I).isNormal (S.lower_normal I h)
      white_incl := fun hJ hK h₁ h₂ x =>
        (congrArg (S.white _ hK) (α.natural _ x)).trans (S.white_incl hJ hK h₁ h₂ _)
      black_incl := fun hJ hK h₁ h₂ x =>
        (congrArg (S.black _ hK) (β.natural _ x)).trans (S.black_incl hJ hK h₁ h₂ _)
      upper_incl := fun hI hK h₁ h₂ x =>
        (congrArg (S.upper _ hK) (δ.natural _ x)).trans (S.upper_incl hI hK h₁ h₂ _)
      lower_incl := fun hI hK h₁ h₂ x =>
        (congrArg (S.lower _ hK) (ε.natural _ x)).trans (S.lower_incl hI hK h₁ h₂ _)
      upper_white := fun hJ hI h x =>
        (congrArg (S.upper _ hI) (δ.natural_white _ x)).trans (S.upper_white hJ hI h _)
      upper_black := fun hJ hI h x =>
        (congrArg (S.upper _ hI) (δ.natural_black _ x)).trans (S.upper_black hJ hI h _)
      lower_white := fun hJ hI h x =>
        (congrArg (S.lower _ hI) (ε.natural_white _ x)).trans (S.lower_white hJ hI h _)
      lower_black := fun hJ hI h x =>
        (congrArg (S.lower _ hI) (ε.natural_black _ x)).trans (S.lower_black hJ hI h _)
      white_white_comm := fun hJ hK h _ _ => S.white_white_comm hJ hK h _ _
      black_black_comm := fun hJ hK h _ _ => S.black_black_comm hJ hK h _ _
      white_black_comm := fun hJ hK _ _ => S.white_black_comm hJ hK _ _
      white_upper_comm := fun hJ hI h _ _ => S.white_upper_comm hJ hI h _ _
      black_upper_comm := fun hJ hI h _ _ => S.black_upper_comm hJ hI h _ _
      white_lower_comm := fun hJ hI h _ _ => S.white_lower_comm hJ hI h _ _
      black_lower_comm := fun hJ hI h _ _ => S.black_lower_comm hJ hI h _ _
      upper_lower_comm := fun hI hK h₁ h₂ _ _ => S.upper_lower_comm hI hK h₁ h₂ _ _ }
  obtain ⟨α', hα, hα'⟩ := α.exists_inverse
  obtain ⟨β', hβ, hβ'⟩ := β.exists_inverse
  obtain ⟨δ', hδ, hδ'⟩ := δ.exists_inverse hα' hβ'
  obtain ⟨ε', hε, hε'⟩ := ε.exists_inverse hα' hβ'
  have hw : ∀ J y, α.hom J (α'.hom J y) = y := fun J y =>
    congrArg (fun γ : NetIso K.src.net K.src.net => γ.hom J y) hα'
  have hb : ∀ J y, β.hom J (β'.hom J y) = y := fun J y =>
    congrArg (fun γ : NetIso K.tgt.net K.tgt.net => γ.hom J y) hβ'
  refine ⟨⟨T, K.sector.separable⟩, ⟨α, β, δ, ε, ContinuousLinearMap.id ℂ S.space,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨⟨α', β', δ', ε', ContinuousLinearMap.id ℂ S.space, fun J h x => ?_, fun J h x => ?_,
      fun I h x => ?_, fun I h x => ?_⟩, SectorHom.ext hα hβ hδ hε rfl,
      SectorHom.ext hα' hβ' hδ' hε' rfl⟩, rfl, rfl⟩
  · exact congrArg (S.white J h) (hw J x).symm
  · exact congrArg (S.black J h) (hb J x).symm
  · exact congrArg (S.upper I h) (hδ' I x).symm
  · exact congrArg (S.lower I h) (hε' I x).symm

/-- The constant defect `ℂ²` between trivial nets. -/
def diagDefect : Defect trivialFiniteNet trivialFiniteNet where
  net := Constant.diag
  isDefect := isDefect_of_surjective_map (fun _ x => ⟨x, rfl⟩)
    fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace StandardForm.C2)
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace StandardForm.C2)

/-- The constant defect of the scalars between trivial nets. -/
def scalarDefect : Defect trivialFiniteNet trivialFiniteNet where
  net := Constant.defect scalarAlgebra scalarAlgebra_mul_comm
  isDefect := isDefect_of_surjective_map (fun _ x => ⟨x, rfl⟩)
    fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)

/-- `ℂ²` as a sector from the diagonal operators above to the scalars below. -/
def halfSectorObj : SectorObj :=
  ⟨trivialFiniteNet, trivialFiniteNet, diagDefect, scalarDefect,
    ⟨Constant.sector Constant.isCommutative_diag scalarAlgebra_mul_comm StandardForm.C2
      Constant.diagRep (ScalarBimodule.act StandardForm.C2) StandardForm.diagStd.rep_normal
      (ScalarBimodule.isNormalMap_act _) (fun _ y => (Constant.act_mul_comm y _).symm),
     inferInstanceAs (TopologicalSpace.SeparableSpace StandardForm.C2)⟩⟩

/-- The first projection of `ℂ²` is no scalar. -/
theorem firstProjection_ne_smul_one (c : ℂ) : Constant.firstProjection ≠ c • 1 := fun h => by
  refine Constant.swap_firstProjection_ne ?_
  rw [h, map_smul, map_one]

/-- **The defect above and the defect below are told apart.** -/
theorem isEmpty_upperFunctor_iso_lowerFunctor :
    IsEmpty (SectorObj.upperFunctor.obj halfSectorObj ⟶ SectorObj.lowerFunctor.obj halfSectorObj) :=
  ⟨fun f => by
    let I : BiInterval := BiInterval.standard
    let e : Constant.diagAlgebra.alg.toStarSubalgebra →⋆ₐ[ℂ] scalarAlgebra.alg.toStarSubalgebra :=
      (f.iso.hom I).toStarAlgHom
    have he : ∀ c : ℂ, e (c • 1) = c • 1 := fun c => by rw [map_smul, map_one]
    obtain ⟨c, hc⟩ : ∃ c : ℂ, e Constant.firstProjection = c • 1 :=
      ⟨_, (NetTests.smul_value (e Constant.firstProjection)).symm⟩
    exact firstProjection_ne_smul_one c ((f.iso.bijective I).1 (hc.trans (he c).symm))⟩

/-- The exchange of the coordinates intertwines a diagonal operator with the exchanged one. -/
theorem swapUnitary_intertwines (x : Constant.diagAlgebra.Elements) :
    (Constant.swapUnitary : StandardForm.C2 →L[ℂ] StandardForm.C2) ∘L x.1 =
      (Constant.swap.toStarAlgHom x).1 ∘L
        (Constant.swapUnitary : StandardForm.C2 →L[ℂ] StandardForm.C2) := by
  refine ContinuousLinearMap.ext fun (v : StandardForm.C2) => ?_
  let a : StandardForm.C2 →L[ℂ] StandardForm.C2 := x.1
  show Constant.swapUnitary (a v) =
    Constant.swapUnitary.conjStarAlgEquiv a (Constant.swapUnitary v)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, Constant.swapUnitary.symm_apply_apply]

/-- **A morphism over an automorphism of the upper defect**: the exchange of the two coordinates
lies over the exchange of the entries above. -/
def halfSwap : halfSectorObj ⟶ halfSectorObj where
  src := NetIso.id _
  tgt := NetIso.id _
  upper := ⟨Constant.swapIso.hom, Constant.swapIso.bijective, Constant.swapIso.natural,
    Constant.swapIso.natural_white, Constant.swapIso.natural_black⟩
  lower := DefectIsoOver.id _
  toCLM := (Constant.swapUnitary : StandardForm.C2 →L[ℂ] StandardForm.C2)
  comm_white _ _ x := (Constant.act_mul_comm x _).symm
  comm_black _ _ x := (Constant.act_mul_comm x _).symm
  comm_upper _ _ x := swapUnitary_intertwines x
  comm_lower _ _ x := (Constant.act_mul_comm x _).symm

/-- It does not lie over the identity of the upper defect. -/
theorem upperFunctor_halfSwap_ne :
    SectorObj.upperFunctor.map halfSwap ≠ 𝟙 _ := fun h =>
  Constant.swap_firstProjection_ne (congrArg
    (fun g : SectorObj.upperFunctor.obj halfSectorObj ⟶ SectorObj.upperFunctor.obj halfSectorObj =>
      g.iso.hom BiInterval.standard Constant.firstProjection) h)

/-- A morphism over the same defect morphisms must intertwine: the identity of `ℂ²` lies over no
morphism that exchanges the entries above. -/
theorem not_comm_upper_id :
    ¬ ∃ f : halfSectorObj ⟶ halfSectorObj,
      SectorObj.upperFunctor.map f = SectorObj.upperFunctor.map halfSwap ∧
        f.toCLM = ContinuousLinearMap.id ℂ _ := by
  rintro ⟨f, hf, hT⟩
  have hu : f.upper.hom BiInterval.standard Constant.firstProjection =
      Constant.swap.toStarAlgHom Constant.firstProjection :=
    congrArg (fun g : SectorObj.upperFunctor.obj halfSectorObj ⟶
      SectorObj.upperFunctor.obj halfSectorObj =>
        g.iso.hom BiInterval.standard Constant.firstProjection) hf
  have h := f.comm_upper BiInterval.standard BiInterval.isUpper_standard Constant.firstProjection
  rw [hT, hu] at h
  exact Constant.swap_firstProjection_ne (Subtype.ext h.symm)

/-- The two ends of both defects of a sector are the same nets. -/
theorem upperFunctor_comp_eq :
    SectorObj.upperFunctor ⋙ DefectObj.srcFunctor = SectorObj.lowerFunctor ⋙ DefectObj.srcFunctor ∧
      SectorObj.upperFunctor ⋙ DefectObj.tgtFunctor =
        SectorObj.lowerFunctor ⋙ DefectObj.tgtFunctor :=
  ⟨rfl, rfl⟩

/-- **An isomorphism of defects commutes with the reversal of a bicoloured interval.** -/
theorem defectIso_hom_flip {A A' B B' : Net} {α : NetIso A A'} {β : NetIso B B'}
    {D : BicolouredNet A B} {D' : BicolouredNet A' B'} (δ : DefectIsoOver α β D D')
    (I : BiInterval) (x : (D.alg I).Elements) :
    δ.hom I.reverse (D.map I.flip x) = D'.map I.flip (δ.hom I x) := δ.natural I.flip x

/-- **Over the identity defect of the diagonal operators the two automorphisms agree.** -/
theorem over_identity_twoPoint_agree (α β : NetIso twoPointNet twoPointNet)
    (δ : DefectIsoOver α β (BicolouredNet.identity twoPointNet)
      (BicolouredNet.identity twoPointNet))
    (K L : Interval) (g : BiInterval.WhiteEmb K BiInterval.standard)
    (g' : BiInterval.BlackEmb L BiInterval.standard) (x : Exchange.alg.Elements) :
    α.hom K x = β.hom L x :=
  (δ.natural_white g x).symm.trans (δ.natural_black g' x)

/-- **No sector lives on a space with an uncountable orthonormal basis.** -/
theorem isEmpty_defectSector_lp {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) :
    IsEmpty (H.sector.space ≃ₗᵢ[ℂ] lp (fun _ : ℝ => ℂ) 2) := by
  refine ⟨fun e => OperatorSeparability.not_separableSpace_lp ℝ ?_⟩
  have := H.separable
  exact e.toHomeomorph.surjective.denseRange.separableSpace e.continuous

/-- **No algebra of a defect acts on a space with an uncountable orthonormal basis.** -/
theorem isEmpty_defect_lp {A B : FiniteNet} (D : Defect A B) (I : BiInterval) :
    IsEmpty ((D.net.alg I).space ≃ₗᵢ[ℂ] lp (fun _ : ℝ => ℂ) 2) := by
  refine ⟨fun e => OperatorSeparability.not_separableSpace_lp ℝ ?_⟩
  have := D.separable I
  exact e.toHomeomorph.surjective.denseRange.separableSpace e.continuous

/-- **Some sector has defects above and below which are not isomorphic.** -/
theorem exists_upper_not_iso_lower :
    ∃ H : SectorObj, IsEmpty (SectorObj.upperFunctor.obj H ⟶ SectorObj.lowerFunctor.obj H) :=
  ⟨halfSectorObj, isEmpty_upperFunctor_iso_lowerFunctor⟩

/-- **An endomorphism by the identity map fixes the action at the upper defect point.** -/
theorem upper_fixed_of_id (H : SectorObj) (f : H ⟶ H)
    (hf : f.toCLM = ContinuousLinearMap.id ℂ _) (I : BiInterval) (h : I.IsUpper)
    (x : (H.upper.net.alg I).Elements) :
    H.sector.sector.upper I h (f.upper.hom I x) = H.sector.sector.upper I h x := by
  have e := f.comm_upper I h x
  rw [hf, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at e
  exact e.symm

/-- **An object of the category of defects is nothing but two nets and a defect.** -/
theorem defectObj_eq (X Y : DefectObj) (hs : X.src = Y.src) (ht : X.tgt = Y.tgt)
    (hd : HEq X.defect Y.defect) : X = Y := by
  obtain ⟨_, _, _⟩ := X
  obtain ⟨_, _, _⟩ := Y
  cases hs
  cases ht
  cases hd
  rfl

/-- **The isomorphism of the defects is part of a morphism**: over the identities of both nets the
constant defect `ℂ²` has an automorphism other than the identity. -/
theorem exists_defectHom_ne_id : ∃ (X : DefectObj) (f : X ⟶ X),
    f.src = NetIso.id X.src.net ∧ f.tgt = NetIso.id X.tgt.net ∧ f ≠ 𝟙 X :=
  ⟨SectorObj.upperFunctor.obj halfSectorObj, SectorObj.upperFunctor.map halfSwap, rfl, rfl,
    upperFunctor_halfSwap_ne⟩

/-- **A sum of two copies of the trivial net is finite.** -/
theorem exists_net_eq_twoPointNet : ∃ A : FiniteNet, A.net = twoPointNet :=
  ⟨twoPointFiniteNet, rfl⟩

/-- **The functions on a countable set are a finite conformal net exactly when the set is
finite.** For an infinite set they are a conformal net that is not finite. -/
theorem exists_net_eq_constantNet_iff (ι : Type) [DecidableEq ι] [Countable ι] :
    (∃ A : FiniteNet, A.net = FurtherNotions.ConformalNets.constantNet ι) ↔ Finite ι := by
  refine ⟨?_, fun _ => ⟨⟨_, FurtherNotions.ConformalNets.isConformal_constantNet,
    FurtherNotions.ConformalNets.isFinite_constantNet ι⟩, rfl⟩⟩
  rintro ⟨A, hA⟩
  exact (FurtherNotions.ConformalNets.isFinite_constantNet_iff ι).1 (hA ▸ A.isFinite)

/-- **A real example that is not constant**: the net of operators on Fock space. -/
def fockFiniteNet : FiniteNet :=
  ⟨FurtherNotions.FockNet.net, FurtherNotions.FockNet.isConformal, FurtherNotions.FockNet.isFinite⟩

/-- In it a proper subinterval has a smaller algebra. -/
theorem not_surjective_map_fockFiniteNet {I J : Interval} (f : Interval.Emb I J)
    (h : f.range ≠ J.carrier) : ¬ Function.Surjective (fockFiniteNet.net.map f) :=
  FurtherNotions.FockNet.not_surjective_map f h

/-- **An irreducible conformal net is finite exactly when its μ-index is.** -/
theorem exists_net_eq_iff_muIndex_ne_top {C : Net} (hC : C.IsConformal) (hi : C.IsIrreducible)
    [Nontrivial (C.alg upperHalf).space] : (∃ A : FiniteNet, A.net = C) ↔ C.muIndex ≠ ⊤ := by
  rw [← FurtherNotions.ConformalNets.isFinite_iff_muIndex_ne_top hC hi]
  exact ⟨fun ⟨A, hA⟩ => hA ▸ A.isFinite, fun h => ⟨⟨C, hC, h⟩, rfl⟩⟩

/-- **Finite conformal nets are closed under finite direct sums.** -/
theorem exists_net_eq_of_isDirectSum {C : Net} (hC : C.IsConformal) {n : ℕ}
    {A : Fin n → FiniteNet} (h : C.IsDirectSum fun i => (A i).net) :
    ∃ D : FiniteNet, D.net = C :=
  ⟨⟨C, hC, FurtherNotions.ConformalNets.isFinite_of_isDirectSum h fun i => (A i).isFinite⟩, rfl⟩

/-- **Finite conformal nets form a symmetric monoidal category** under the tensor product. -/
theorem exists_symmetricCategory_net :
    ∃ (_ : MonoidalCategory FiniteNet) (_ : SymmetricCategory FiniteNet), ∀ A B : FiniteNet,
      Nonempty (Net.TensorProduct A.net B.net (A ⊗ B).net) :=
  ⟨FiniteNet.monoidalCategory, FiniteNet.symmetricCategory, fun A B => ⟨A.tensorProduct B⟩⟩

/-- **The identity defect of a finite conformal net is a defect.** -/
theorem exists_defect_identity (A : FiniteNet) :
    ∃ D : Defect A A, D.net = BicolouredNet.identity A.net :=
  ⟨⟨BicolouredNet.identity A.net, A.isConformal.isDefect_identity,
    fun I => A.isConformal.separable I.oriented⟩, rfl⟩

/-- **The counit and the unit of the duality of a finite conformal net are defects**: the
evaluation `r` from the tensor product with the opposite net to the trivial net, and the
coevaluation `s` back. -/
theorem exists_defect_counit_unit (A : FiniteNet) :
    ∃ (T : FiniteNet) (τ : Net.TensorProduct A.net A.net.reverse T.net)
      (r : Defect T trivialFiniteNet) (s : Defect trivialFiniteNet T),
      Net.IsEvaluation τ r.net ∧ Net.IsCoevaluation τ.swap s.net := by
  obtain ⟨T, τ, r, s, -, -, -, -, -, -, -, -, h, -⟩ := exists_adjunctionBundles A fun T _ ⟨σ⟩ =>
    isFinite_tensorProduct σ A.isConformal A.isFinite A.isConformal.reverse A.isFinite.reverse
  exact ⟨T, τ, r, s, h⟩

/-- **Between trivial nets the defects are the constant functors**: by strong additivity an interval
has the algebra of each smaller one. -/
theorem exists_net_eq_iff_surjective {A B : FiniteNet} (hA : A.net = Net.trivial)
    (hB : B.net = Net.trivial) (N : BicolouredNet A.net B.net)
    (hN : ∀ I, TopologicalSpace.SeparableSpace (N.alg I).space) :
    (∃ D : Defect A B, D.net = N) ↔
      ∀ (I J : BiInterval) (f : BiInterval.Emb I J), Function.Surjective (N.map f) := by
  obtain ⟨_, _, _⟩ := A
  obtain ⟨_, _, _⟩ := B
  cases hA
  cases hB
  exact ⟨fun ⟨D, h⟩ _ _ f => h ▸ D.isDefect.surjective_map_of_trivial f,
    fun h => ⟨⟨N, (BicolouredNet.isDefect_iff_surjective hN).2 fun f => h _ _ f, hN⟩, rfl⟩⟩

/-- **The direct sum of two defects is a defect.** It is formed interval by interval: its algebras
are the products of those of the two defects. -/
theorem exists_defect_directSum {A B : FiniteNet} (D E : Defect A B) :
    ∃ (F : Defect A B) (π : ∀ I, (F.net.alg I).Elements →⋆ₐ[ℂ] (D.net.alg I).Elements)
      (ρ : ∀ I, (F.net.alg I).Elements →⋆ₐ[ℂ] (E.net.alg I).Elements),
      (∀ I, Function.Bijective fun x => (π I x, ρ I x)) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J) x,
        π J (F.net.map f x) = D.net.map f (π I x) ∧ ρ J (F.net.map f x) = E.net.map f (ρ I x)) ∧
      (∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) x,
        π I (F.net.white g x) = D.net.white g x ∧ ρ I (F.net.white g x) = E.net.white g x) ∧
      ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) x,
        π I (F.net.black g x) = D.net.black g x ∧ ρ I (F.net.black g x) = E.net.black g x :=
  ⟨⟨FurtherNotions.ConformalNets.sumDefect D.net E.net,
      FurtherNotions.ConformalNets.isDefect_sumDefect D.isDefect E.isDefect, fun I =>
        have := D.separable I
        have := E.separable I
        ((WithLp.prodContinuousLinearEquiv 2 ℂ (D.net.alg I).space
          (E.net.alg I).space).symm.surjective.denseRange).separableSpace
            (ContinuousLinearEquiv.continuous _)⟩,
    FurtherNotions.ConformalNets.toFirst D.net E.net, FurtherNotions.ConformalNets.toSecond D.net E.net,
    FurtherNotions.ConformalNets.bijective_toFirst_toSecond D.net E.net,
    fun _ _ => ⟨FurtherNotions.ConformalNets.toFirst_map _ _,
      FurtherNotions.ConformalNets.toSecond_map _ _⟩,
    fun _ _ => ⟨FurtherNotions.ConformalNets.toFirst_white _ _,
      FurtherNotions.ConformalNets.toSecond_white _ _⟩,
    fun _ _ => ⟨FurtherNotions.ConformalNets.toFirst_black _ _,
      FurtherNotions.ConformalNets.toSecond_black _ _⟩⟩

/-- **Defects form a symmetric monoidal category** under the tensor product. -/
theorem exists_symmetricCategory_defect :
    ∃ (_ : MonoidalCategory DefectObj) (_ : SymmetricCategory DefectObj), ∀ X Y : DefectObj,
      ∃ (τ : Net.TensorProduct X.src.net Y.src.net (X ⊗ Y).src.net)
        (σ : Net.TensorProduct X.tgt.net Y.tgt.net (X ⊗ Y).tgt.net),
        Nonempty (BicolouredNet.TensorProduct τ σ X.defect.net Y.defect.net (X ⊗ Y).defect.net) :=
  ⟨DefectObj.monoidalCategory, DefectObj.symmetricCategory, fun X Y =>
    ⟨X.src.tensorProduct Y.src, X.tgt.tensorProduct Y.tgt, ⟨X.tensorProduct Y⟩⟩⟩

/-- The diagonal operators as a defect from the trivial net to the net of diagonal operators. -/
def mixedDefect : Defect trivialFiniteNet twoPointFiniteNet :=
  ⟨FurtherNotions.ConformalNets.MixedDefect.net, FurtherNotions.ConformalNets.MixedDefect.isDefect,
    fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace Plane.Space)⟩

/-- Its source is the trivial net and its target the net of diagonal operators. -/
theorem srcFunctor_mixedDefect :
    DefectObj.srcFunctor.obj ⟨_, _, mixedDefect⟩ = trivialFiniteNet ∧
      DefectObj.tgtFunctor.obj ⟨_, _, mixedDefect⟩ = twoPointFiniteNet := ⟨rfl, rfl⟩

/-- **The source and the target of a defect need not be isomorphic.** -/
theorem exists_source_not_iso_target :
    ∃ X : DefectObj, IsEmpty (DefectObj.srcFunctor.obj X ⟶ DefectObj.tgtFunctor.obj X) :=
  ⟨⟨_, _, mixedDefect⟩, isEmpty_trivial_twoPoint⟩

/-- **Every defect has a vacuum sector.** -/
theorem exists_vacuumSector {A B : FiniteNet} (D : Defect A B) :
    ∃ H : DefectSector D D, H.sector.IsVacuum := by
  obtain ⟨H, hH⟩ := exists_isVacuum D
  have := D.separable BiInterval.standard
  exact ⟨⟨H, separableSpace_of_isVacuum hH⟩, hH⟩

/-- **Every object of the category of defects is the source and the target of a sector**, its vacuum
sector. -/
theorem exists_sectorObj_eq (X : DefectObj) :
    ∃ H : SectorObj, SectorObj.upperFunctor.obj H = X ∧ SectorObj.lowerFunctor.obj H = X :=
  let ⟨H, _⟩ := exists_vacuumSector X.defect
  ⟨⟨X.src, X.tgt, X.defect, X.defect, H⟩, rfl, rfl⟩

/-- **An irreducible sector between commutative defects of trivial nets is a line.** Irreducible
ones are those with exactly one idempotent endomorphism besides the identity. -/
theorem finrank_space_eq_one {A B : FiniteNet} {D E : Defect A B} (hA : A.net = Net.trivial)
    (hB : B.net = Net.trivial) (hD : ∀ I (x y : (D.net.alg I).Elements), x * y = y * x)
    (hE : ∀ I (x y : (E.net.alg I).Elements), x * y = y * x) (H : DefectSector D E)
    (hH : ∃! e : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H⟩, e ≠ 𝟙 _ ∧ e ≫ e = e ∧
      SectorObj.upperFunctor.map e = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map e = 𝟙 (⟨A, B, E⟩ : DefectObj)) :
    Module.finrank ℂ H.sector.space = 1 :=
  H.finrank_space_eq_one hA hB hD hE hH

/-- **There are four irreducible sectors from `ℂ²` to `ℂ²`** between trivial nets, up to
isomorphisms over the identities of both defects. -/
theorem exists_four_irreducible {A : FiniteNet} (hA : A.net = Net.trivial) (D : Defect A A)
    (hD : HEq D.net LineTensor.twoPoint) :
    ∃ L : Bool × Bool → DefectSector D D,
      (∀ i j, (∃ f : (⟨A, A, D, D, L i⟩ : SectorObj) ≅ ⟨A, A, D, D, L j⟩,
        SectorObj.upperFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj) ∧
          SectorObj.lowerFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj)) → i = j) ∧
      ∀ H : DefectSector D D,
        (∃! e : (⟨A, A, D, D, H⟩ : SectorObj) ⟶ ⟨A, A, D, D, H⟩, e ≠ 𝟙 _ ∧ e ≫ e = e ∧
          SectorObj.upperFunctor.map e = 𝟙 (⟨A, A, D⟩ : DefectObj) ∧
            SectorObj.lowerFunctor.map e = 𝟙 (⟨A, A, D⟩ : DefectObj)) ↔
          ∃ i, ∃ f : (⟨A, A, D, D, H⟩ : SectorObj) ≅ ⟨A, A, D, D, L i⟩,
            SectorObj.upperFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj) ∧
              SectorObj.lowerFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj) :=
  DiagonalSectors.exists_irreducible hA D hD

/-- **Sectors form a symmetric monoidal category** under the tensor product. -/
theorem exists_symmetricCategory_sector :
    ∃ (_ : MonoidalCategory SectorObj) (_ : SymmetricCategory SectorObj), ∀ H K : SectorObj,
      ∃ (τ : Net.TensorProduct H.src.net K.src.net (H ⊗ K).src.net)
        (σ : Net.TensorProduct H.tgt.net K.tgt.net (H ⊗ K).tgt.net)
        (φ : BicolouredNet.TensorProduct τ σ H.upper.net K.upper.net (H ⊗ K).upper.net)
        (ψ : BicolouredNet.TensorProduct τ σ H.lower.net K.lower.net (H ⊗ K).lower.net)
        (U : (H ⊗ K).sector.sector.space ≃ₗᵢ[ℂ]
          HilbertTensor H.sector.sector.space K.sector.sector.space),
        Sector.IsTensor φ ψ H.sector.sector K.sector.sector (H ⊗ K).sector.sector U :=
  ⟨SectorObj.monoidalCategory, SectorObj.symmetricCategory, fun H K =>
    ⟨_, _, _, _, _, SectorObj.isTensor H K⟩⟩

/-- The line with the scalars acting above and the first entry of a diagonal operator below. -/
def entrySectorObj : SectorObj :=
  ⟨trivialFiniteNet, trivialFiniteNet, scalarDefect, diagDefect,
    ⟨Constant.sector scalarAlgebra_mul_comm Constant.isCommutative_diag ℂ (ScalarBimodule.act ℂ)
      (scalarAlgebra.alg.toStarSubalgebra.subtype.comp Constant.character.toStarAlgHom)
      (ScalarBimodule.isNormalMap_act ℂ) Constant.character.isNormal
      (fun x _ => Constant.act_mul_comm x _),
     inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)⟩⟩

/-- **The defect below acts**: its automorphisms over the identities of the nets need not lift to
the sector. The exchange of the entries of `ℂ²` moves the character by which they act. -/
theorem exists_lower_not_lift :
    ∃ (H : SectorObj) (φ : SectorObj.lowerFunctor.obj H ⟶ SectorObj.lowerFunctor.obj H),
      φ.src = NetIso.id _ ∧ φ.tgt = NetIso.id _ ∧
        ∀ f : H ≅ H, SectorObj.lowerFunctor.map f.hom ≠ φ := by
  refine ⟨entrySectorObj, ⟨NetIso.id _, NetIso.id _, ⟨Constant.swapIso.hom,
    Constant.swapIso.bijective, Constant.swapIso.natural, Constant.swapIso.natural_white,
    Constant.swapIso.natural_black⟩⟩, rfl, rfl, fun f hf => ?_⟩
  let I : BiInterval := BiInterval.standard.reverse
  let T : ℂ →L[ℂ] ℂ := f.hom.toCLM
  have hu : f.hom.lower.hom I Constant.firstProjection =
      Constant.swap.toStarAlgHom Constant.firstProjection :=
    congrArg (fun g : SectorObj.lowerFunctor.obj entrySectorObj ⟶
      SectorObj.lowerFunctor.obj entrySectorObj => g.iso.hom I Constant.firstProjection) hf
  have h₀ : Constant.entry (Constant.swap.toStarAlgHom Constant.firstProjection) = 0 :=
    (Constant.entry_eq (Constant.conj_swapUnitary_diagOp _)).trans (by simp)
  have h₁ : Constant.entry Constant.firstProjection = 1 :=
    Constant.entry_eq (d := ![1, 0]) rfl
  have h : T (Constant.entry Constant.firstProjection • 1) =
      Constant.entry (f.hom.lower.hom I Constant.firstProjection) • T 1 :=
    congrArg (fun S : ℂ →L[ℂ] ℂ => S 1)
      (f.hom.comm_lower I BiInterval.isLower_standard_reverse Constant.firstProjection)
  rw [hu, h₀, h₁, one_smul, zero_smul] at h
  have h' : f.inv.toCLM (T 1) = (1 : ℂ) :=
    congrArg (fun g : entrySectorObj ⟶ entrySectorObj => g.toCLM (1 : ℂ)) f.hom_inv_id
  rw [h] at h'
  exact (zero_ne_one : (0 : ℂ) ≠ 1) ((map_zero f.inv.toCLM).symm.trans h')

end FieldTheoryResults.ConformalNets.BasicTests

end
