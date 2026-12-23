import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.TwoB

/-!
# Certificate for weight 2, part 3

Windows that exclude a vertex of least weight 2, with the reasons for their successors, each
list checked by the kernel.
-/

namespace Cluster.Quiv.Certificate

/-- Lines 511 to 525 of the certificate for weight 2. -/
def lines2_24 : List Line := [
  ⟨7, 630432099142347503312339486469666739959617596863694152143512522664887944993066157780456098379855821255523570861211664,
    17826048, 0, .between 2 5, [
      .part 7 2 336897, .part 8 9 262677, .part 4 2 156673, .part 8 9 262677, .part 8 9 262677,
      .part 10 10 156673, .part 4 2 156673, .part 10 10 156673, .part 4 2 156673, .part 8 9 262677,
      .part 8 9 262677, .part 8 9 262677, .part 8 9 262677, .part 10 10 156673, .part 4 2 156673]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724441652943473440762218265032782606073733270428924578285983988480570929916687174493798416,
    286327040, 885443715538058477568, .between 4 5, [
      .part 10 0 5448705, .part 2 2 1045, .part 10 1 1180500, .part 2 2 1045, .part 2 2 1045,
      .part 2 2 1045, .part 10 1 1180500, .part 10 1 1180500, .part 10 1 1180500,
      .part 10 1 1180500, .part 10 1 1180500, .part 10 1 1180500, .part 2 2 1045, .part 2 2 1045,
      .part 2 2 1045, .part 2 2 1045, .part 2 2 1045, .part 2 2 1045, .part 10 1 1180500,
      .part 10 1 1180500, .part 10 1 1180500]⟩,
  ⟨9, 14059105607947488696285909967933408114791494155442697887360077538577535359793033631345999685698265299668466642767593834264586622813861651775778615525328319152144,
    4580245504, 295147905179352825856, .between 4 6, [
      .part 4 10 3302401, .part 4 3 1121, .part 4 3 1601, .part 4 3 1121, .part 4 3 1121,
      .part 4 3 1121, .part 4 3 1601, .part 4 3 1601, .part 4 3 1601, .part 4 3 1601,
      .part 4 3 1601, .part 4 3 1601, .part 4 3 1121, .part 4 3 1121, .part 4 3 1121,
      .part 4 3 1121, .part 4 3 1121, .part 4 3 1121, .part 4 3 1601, .part 4 3 1601,
      .part 4 3 1601]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724441652943473440762218265032782606073733270428924578285983988480570929916687174493798416,
    286327040, 295147905179352825856, .between 2 5, [
      .earlier 24 1 1985229328 false, .part 1 11 16917, .earlier 16 7 1181962528 true,
      .part 1 11 16917, .part 1 11 16917, .part 1 11 16917, .part 4 2 148993, .part 9 1 39,
      .earlier 24 2 36344967696 false, .part 4 2 148993, .part 9 1 39,
      .earlier 24 2 36344967696 false, .part 1 11 16917, .part 1 11 16917, .part 1 11 16917,
      .part 1 11 16917, .part 1 11 16917, .part 1 11 16917, .part 4 2 148993, .part 9 1 39,
      .earlier 24 2 36344967696 false]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724441652943473440762218265032782606073733270428924578285983988480570929916687174493798416,
    286327040, 0, .between 2 4, [
      .earlier 24 3 1985229328 false, .part 5 12 804, .part 5 11 834, .part 5 12 804,
      .part 5 12 804, .part 5 12 804, .part 5 12 804, .part 5 11 834, .part 5 11 834,
      .part 5 11 834, .part 5 11 834, .part 5 11 834, .part 5 11 834, .part 5 11 834,
      .part 5 11 834, .part 5 12 804, .part 5 12 804, .part 5 12 804, .part 5 12 804,
      .part 5 12 804, .part 5 12 804, .part 5 12 804, .part 5 12 804, .part 5 11 834,
      .part 5 11 834, .part 5 11 834, .part 5 11 834]⟩,
  ⟨7, 630432099142347503312339486469666739959617596863694152553281723950930465233965746128921938881481866397487382357082128,
    17895936, 0, .between 2 3, [
      .earlier 23 18 106181136 false, .earlier 23 19 106181136 false,
      .earlier 23 22 106181136 false, .earlier 23 23 106181136 false, .part 0 10 309,
      .part 9 2 393747, .earlier 23 24 1985229328 false, .earlier 24 0 106181136 false,
      .part 0 10 339, .part 2 2 1555, .earlier 24 4 1985229328 false,
      .earlier 24 0 106181136 false, .part 0 10 339, .part 2 2 1555,
      .earlier 24 4 1985229328 false, .earlier 23 23 106181136 false, .part 0 10 309,
      .part 9 2 393747, .earlier 23 24 1985229328 false, .earlier 23 23 106181136 false,
      .part 0 10 309, .part 9 2 393747, .earlier 23 24 1985229328 false,
      .earlier 24 0 106181136 false, .part 0 10 339, .part 2 2 1555, .earlier 24 4 1985229328 false]⟩,
  ⟨5, 1852673427797059538153275090440517064394955676354796208854308990854922003021840,
    70160, 0, .around 1, [
      .earlier 21 13 274960 false, .glue [9538, 4898], .part 3 6 19, .small 0 4,
      .earlier 16 9 4411920 false, .earlier 16 14 274960 false, .small 0 3, .part 5 0 65,
      .earlier 19 12 4411920 false, .small 2 0, .part 5 0 65, .earlier 20 6 4411920 false,
      .part 3 6 19, .part 3 6 19, .part 3 6 19, .part 0 10 16897, .small 0 1,
      .earlier 23 1 5517840 false, .earlier 20 9 4411920 false, .earlier 23 1 4411920 false,
      .part 5 0 65, .earlier 24 5 106181136 false, .part 3 6 19, .part 0 10 16897,
      .earlier 20 9 4411920 false, .small 2 0, .small 0 1, .earlier 23 1 4411920 false,
      .part 5 0 65, .part 3 6 19, .part 5 0 65, .earlier 20 6 4411920 false, .part 3 6 19,
      .earlier 23 1 5517840 false, .earlier 24 5 90452496 false, .small 2 0, .part 5 0 65,
      .earlier 20 6 4411920 false, .part 3 6 19, .part 3 6 19, .part 3 6 19, .part 0 10 16897,
      .small 0 1, .earlier 23 1 5517840 false, .earlier 20 9 4411920 false,
      .earlier 23 1 4411920 false, .part 5 0 65, .earlier 24 5 106181136 false]⟩,
  ⟨5, 31495448272550005566587447252664621476225868325666944549301432888921205784969232,
    69632, 0, .between 3 4, [
      .part 9 2 262675, .glue [529, 21538, 13634, 305], .part 7 6 16915, .part 9 8 336897,
      .part 7 6 16915, .part 7 6 16915, .part 9 8 336897, .part 9 8 336897, .part 7 6 16915]⟩,
  ⟨3, 340282366920938463463374607431768211472,
    544, 0, .around 1, [
      .small 0 1, .glue [4898], .earlier 16 10 12816 false, .earlier 16 15 528 false,
      .earlier 19 13 12816 false, .earlier 20 7 12816 false, .earlier 20 10 12816 false,
      .earlier 24 6 274960 false, .earlier 20 10 12816 false, .earlier 20 7 12816 false,
      .earlier 24 6 213520 false, .earlier 20 7 12816 false, .earlier 20 10 12816 false,
      .earlier 24 6 274960 false, .small 49 0, .small 49 0, .small 33 0, .small 33 0,
      .earlier 24 7 274960 false, .earlier 24 7 274960 false]⟩,
  ⟨2, 16,
    32, 0, .neighbour, [
      .earlier 13 12 528 false, .earlier 24 8 528 false]⟩,
  ⟨3, 4722366482869645213728,
    272, 0, .between 1 2, [
      .part 9 3 513, .part 11 3 18, .glue [529, 529], .part 11 3 18, .part 9 3 769, .part 9 3 769,
      .part 11 3 18, .part 11 3 18, .part 9 3 769]⟩,
  ⟨3, 5444517870735015415413993718908291383328,
    272, 0, .between 1 2, [
      .part 5 0 513, .glue [529, 529], .part 11 4 513, .part 5 0 769, .part 11 4 513,
      .part 11 4 513, .part 5 0 769, .part 5 0 769, .part 11 4 513]⟩,
  ⟨4, 100433627766186893615169205679486609008342445634816791543840,
    4368, 0, .between 1 2, [
      .part 9 3 513, .part 11 3 18, .part 5 0 769, .part 11 3 18, .part 11 3 18, .glue [529, 529],
      .part 5 0 769, .glue [529, 529], .part 5 0 769, .part 11 3 18, .part 11 3 18, .part 11 3 18,
      .part 11 3 18, .glue [529, 529], .part 5 0 769]⟩,
  ⟨2, 32,
    32, 0, .around 1, [
      .glue [529, 529], .earlier 24 10 528 false, .earlier 24 11 528 false,
      .earlier 24 12 12816 false, .earlier 24 12 8976 false, .earlier 24 12 12816 false]⟩,
  ⟨1, 0,
    0, 0, .neighbour, [
      .earlier 24 9 16 false, .earlier 24 9 16 true, .earlier 24 13 16 false,
      .earlier 24 13 16 true]⟩]

/-- The windows up to chunk 24 of the certificate for weight 2. -/
def known2_24 : List (List State) := known2_23 ++ [lines2_24.map Line.state]

/-- Chunk 24 of the certificate for weight 2 passes the check. -/
theorem check2_24 : chunkOK 2 parts known2_23 [] lines2_24 = true := by
  decide +kernel

end Cluster.Quiv.Certificate
